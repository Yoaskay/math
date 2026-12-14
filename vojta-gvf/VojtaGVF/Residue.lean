module

public import VojtaGVF.Spectrum
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

/-!
The completed residue field. In the bounded product the seminorm kernel
is maximal, so there is no further fraction field to take.
-/
section Residue
open Filter Topology
namespace VojtaGVF.Bounded
variable {I : Type} {K : I → Type} [∀ i, Field (K i)]
  (v : ∀ i, AbsoluteValue (K i) ℝ) (u : Ultrafilter I)
local notation "p" => Subtype.val (point v u)

def kernel : Ideal (bounded v) where
  carrier := {x | p x = 0}
  zero_mem' := map_zero p
  add_mem' := by
    intro a b ha hb
    apply le_antisymm _ (apply_nonneg _ _)
    exact (map_add_le_add p _ _).trans (by rw [show p a = 0 from ha, show p b = 0 from hb, add_zero])
  smul_mem' := by
    intro a x hx
    change p (a * x) = 0
    rw [map_mul, show p x = 0 from hx, mul_zero]

theorem mem_kernel (x : bounded v) :
    x ∈ kernel v u ↔ Tendsto (fun i => v i (x.val i)) u (𝓝 0) := by
  constructor
  · intro h
    rw [← (show p x = 0 from h)]
    exact value_lim x u
  · exact fun h => tendsto_nhds_unique (value_lim x u) h

instance kernel_maximal : (kernel v u).IsMaximal := by
  classical
  apply Ideal.isMaximal_iff.mpr
  refine ⟨fun h => one_ne_zero ((map_one p).symm.trans h), ?_⟩
  intro J x hj hx hxJ
  have ht := value_lim x u
  have hpos : 0 < value x u := lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hx)
  obtain ⟨b, hb, hb'⟩ := exists_between hpos
  obtain ⟨y, hxy, -⟩ := local_inverse x hb
  have hs : {i | b ≤ v i (x.val i)} ∈ u := ht.eventually (le_mem_nhds hb')
  have h : 1 - x * y ∈ kernel v u := by
    rw [mem_kernel, hxy]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs] with i hi
    simp [show b ≤ v i (x.val i) from hi]
  simpa using J.add_mem (hj h) (J.mul_mem_right y hxJ)

open scoped Ideal.Quotient

abbrev Residue := (bounded v) ⧸ kernel v u

instance residueField : Field (Residue v u) := Ideal.Quotient.field _

local notation "q" => Ideal.Quotient.mk (kernel v u)

def qval (x : Residue v u) : ℝ :=
  p (Ideal.Quotient.mk_surjective x).choose

private lemma qval_mk (x : bounded v) : qval v u (q x) = p x := by
  let y := (Ideal.Quotient.mk_surjective (q x)).choose
  have hy : q y = q x := (Ideal.Quotient.mk_surjective (q x)).choose_spec
  have le {a b : bounded v} (h : q a = q b) : p a ≤ p b := by
    have hh : p (a - b) = 0 := Ideal.Quotient.eq.mp h
    have hle := map_add_le_add p (a-b) b
    rwa [sub_add_cancel, hh, zero_add] at hle
  exact le_antisymm (le hy) (le hy.symm)

def residueAbs : AbsoluteValue (Residue v u) ℝ where
  toFun := qval v u
  map_mul' := by
    intro a b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, qval_mk, qval_mk, qval_mk, map_mul]
  nonneg' _ := apply_nonneg p _
  eq_zero' := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [qval_mk, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  add_le' := by
    intro a b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, qval_mk, qval_mk, qval_mk]
    exact map_add_le_add _ _ _

/-- The actual completion of the quotient at the point of the spectrum. -/
abbrev H := (residueAbs v u).Completion

def specialize : bounded v →+* H v u :=
  UniformSpace.Completion.coeRingHom.comp
    ((WithAbs.equiv (residueAbs v u)).symm.toRingHom.comp q)

@[simp] theorem norm_specialize (x : bounded v) :
    ‖specialize v u x‖ = value x u := by
  change ‖((WithAbs.equiv (residueAbs v u)).symm (q x) : H v u)‖ = _
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs]
  exact qval_mk v u x

theorem specialize_lim (x : bounded v) :
    Tendsto (fun i => v i (x.val i)) u (𝓝 ‖specialize v u x‖) := by
  rw [norm_specialize]
  exact value_lim x u

theorem dense_specialize : DenseRange (specialize v u) := by
  have h : Function.Surjective (fun x => (WithAbs.equiv (residueAbs v u)).symm (q x)) :=
    (WithAbs.equiv _).symm.surjective.comp Ideal.Quotient.mk_surjective
  exact UniformSpace.Completion.denseRange_coe.comp h.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem specialize_eq {x y : bounded v} (he : ∀ᶠ i in u, x.val i = y.val i) :
    specialize v u x = specialize v u y := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  refine tendsto_nhds_unique (specialize_lim _ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [he] with i hi
  simp [hi]

end VojtaGVF.Bounded

end Residue

section ValueGroup
open Filter Topology Set
open scoped ENNReal
namespace VojtaGVF

/-- §2, equation (2.8). This only refers to the norm on the field. In particular
the infimum over an empty set is infinity, not zero. -/
def gamma (L : Type) [NormedField L] : ℝ≥0∞ :=
  ⨅ x : L, ⨅ (_ : 0 < ‖x‖), ⨅ (_ : ‖x‖ < 1), ENNReal.ofReal (-Real.log ‖x‖)

theorem gamma_le {L : Type} [NormedField L] {x : L} (hx : 0 < ‖x‖) (h : ‖x‖ < 1) :
    gamma L ≤ ENNReal.ofReal (-Real.log ‖x‖) :=
  iInf_le_of_le x (iInf_le_of_le hx (iInf_le _ h))

/-- Test the gap on any dense subset. This also handles completion. -/
theorem le_gamma_of_dense {L A : Type} [NormedField L] {f : A → L}
    (hd : DenseRange f) {b : ℝ≥0∞}
    (h : ∀ y, 0 < ‖f y‖ → ‖f y‖ < 1 → b ≤ ENNReal.ofReal (-Real.log ‖f y‖)) :
    b ≤ gamma L := by
  refine le_iInf fun x => le_iInf fun hp => le_iInf fun hx => ?_
  by_contra! hb
  have hl : Tendsto (fun z : L => ENNReal.ofReal (-Real.log ‖z‖)) (𝓝 x)
      (𝓝 (ENNReal.ofReal (-Real.log ‖x‖))) :=
    ENNReal.tendsto_ofReal (((continuous_norm.tendsto x).log hp.ne').neg)
  obtain ⟨y, hy, hy', hs⟩ := hd.mem_nhds
    (((continuous_norm.tendsto x).eventually (lt_mem_nhds hp)).and
      (((continuous_norm.tendsto x).eventually (gt_mem_nhds hx)).and
        (hl.eventually (gt_mem_nhds hb))))
  exact hs.not_ge (h y hy hy')

section Mesh
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

/-- Round a log size upwards to a multiple of an available log size. -/
theorem round_log {e t : ℝ} (he : 0 < e) (ht : 0 < t)
    (hex : ∃ x, v x = Real.exp (-e)) :
    ∃ y, Real.exp (-(t+e)) ≤ v y ∧ v y ≤ Real.exp (-t) := by
  obtain ⟨x, hx⟩ := hex
  refine ⟨x ^ ⌈t/e⌉₊, ?_⟩
  rw [map_pow, hx, ← Real.exp_nat_mul, Real.exp_le_exp, Real.exp_le_exp, mul_neg]
  have h₁ := (div_le_iff₀ he).mp (Nat.le_ceil (t/e))
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht.le he.le)) he
  rw [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at h₂
  exact ⟨neg_le_neg h₂.le, neg_le_neg h₁⟩

end Mesh

namespace Bounded
variable {I : Type} {K : I → Type} [∀ i, Field (K i)]
  {v : ∀ i, AbsoluteValue (K i) ℝ} {u : Ultrafilter I}

/-- Exact lower gap at finite places, zero at infinite places. The available
log size may be slightly larger, e.g. log(2)/s at an infinite place. -/
structure Mesh (v : ∀ i, AbsoluteValue (K i) ℝ) (u : Ultrafilter I) (d e : I → ℝ) : Prop where
  nonneg (i) : 0 ≤ d i
  lower (i) (x : K i) : 0 < v i x → v i x < 1 → d i ≤ -Real.log (v i x)
  pos (i) : 0 < e i
  realize (i) : ∃ x, v i x = Real.exp (-e i)
  error : Tendsto (fun i => e i - d i) u (𝓝 0)

variable {d e : I → ℝ}

private theorem lower_gap (h : Mesh v u d e) {b : ℝ≥0∞}
    (hb : Tendsto (fun i => ENNReal.ofReal (d i)) u (𝓝 b)) :
    b ≤ gamma (H v u) := by
  refine le_gamma_of_dense (dense_specialize v u) (fun x hp hx => ?_)
  have ht := specialize_lim v u x
  refine le_of_tendsto_of_tendsto hb (ENNReal.tendsto_ofReal (ht.log hp.ne').neg) ?_
  filter_upwards [ht.eventually (lt_mem_nhds hp), ht.eventually (gt_mem_nhds hx)] with i hi hi'
  exact ENNReal.ofReal_le_ofReal (h.lower _ _ hi hi')

private theorem upper_gap (h : Mesh v u d e) {b : ℝ≥0∞}
    (hb : Tendsto (fun i => ENNReal.ofReal (d i)) u (𝓝 b)) :
    gamma (H v u) ≤ b := by
  by_cases htop : b = ∞
  · exact htop ▸ le_top
  have hd : Tendsto d u (𝓝 b.toReal) :=
    ((ENNReal.tendsto_toReal htop).comp hb).congr fun i => ENNReal.toReal_ofReal (h.nonneg i)
  have he : Tendsto e u (𝓝 b.toReal) := by
    simpa only [sub_add_cancel, zero_add] using h.error.add hd
  have hint : Tendsto (fun t : ℝ => ENNReal.ofReal (t + b.toReal)) (𝓝[>] 0) (𝓝 b) := by
    have hh : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [id_eq, zero_add, ENNReal.ofReal_toReal htop] using
      ENNReal.tendsto_ofReal (hh.add (tendsto_const_nhds (x := b.toReal)))
  apply ge_of_tendsto hint
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  choose x hx hx' using fun i => round_log (v i) (h.pos i) ht (h.realize i)
  let y : bounded v := ⟨x, Real.exp (-t), hx'⟩
  have hl := specialize_lim v u y
  have hu := (le_of_tendsto' hl hx').trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hlo : Real.exp (-(t + b.toReal)) ≤ ‖specialize v u y‖ :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.add he).neg.rexp) hl hx
  have hp := (Real.exp_pos _).trans_le hlo
  refine (gamma_le hp hu).trans (ENNReal.ofReal_le_ofReal ?_)
  exact neg_le.mp ((Real.le_log_iff_exp_le hp).mpr hlo)

/-- Lemma 2.4, including both endpoints, as a statement about the *completion*. -/
theorem gamma_limit (h : Mesh v u d e) :
    Tendsto (fun i => ENNReal.ofReal (d i)) u (𝓝 (gamma (H v u))) := by
  let b := Ultrafilter.extend (fun i => ENNReal.ofReal (d i)) u
  have hb : Tendsto (fun i => ENNReal.ofReal (d i)) u (𝓝 b) :=
    ultrafilter_extend_eq_iff.mp rfl
  rwa [show gamma (H v u) = b from le_antisymm (upper_gap h hb) (lower_gap h hb)]

theorem gamma_continuous {S : Set (Ultrafilter I)} (h : ∀ u ∈ S, Mesh v u d e) :
    ContinuousOn (fun u => gamma (H v u)) S :=
  (continuous_ultrafilter_extend (fun i => ENNReal.ofReal (d i))).continuousOn.congr
    fun u hu => (ultrafilter_extend_eq_iff.mpr (gamma_limit (h u hu))).symm

end Bounded

/-- Min is taken in the extended ray *before* converting to a real number. -/
def cutoff (l : ℝ) (g : ℝ≥0∞) : ℝ := (min (ENNReal.ofReal l) g).toReal

theorem tendsto_cutoff {I : Type} {f : Filter I} {l : I → ℝ} {g : I → ℝ≥0∞}
    {a : ℝ} {b : ℝ≥0∞} (hl : Tendsto l f (𝓝 a)) (hg : Tendsto g f (𝓝 b)) :
    Tendsto (fun i => cutoff (l i) (g i)) f (𝓝 (cutoff a b)) :=
  (ENNReal.tendsto_toReal ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top).ne).comp
    ((ENNReal.tendsto_ofReal hl).min hg)

theorem cutoff_ofReal {l g : ℝ} (hl : 0 ≤ l) (hg : 0 ≤ g) :
    cutoff l (ENNReal.ofReal g) = min l g := by
  rw [cutoff, ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (le_min hl hg)]

end VojtaGVF

end ValueGroup

section Values
open Filter Topology
open scoped ENNReal
namespace VojtaGVF

/-- Logarithms of the norms of all nonzero elements, with both signs. -/
def logs (L : Type) [NormedField L] : Set ℝ :=
  {t | ∃ x : L, x ≠ 0 ∧ Real.log ‖x‖ = t}

theorem gamma_top_iff (L : Type) [NormedField L] :
    gamma L = ∞ ↔ ∀ x : L, x ≠ 0 → ‖x‖ = 1 := by
  constructor
  · intro h x hx
    have hmin (y : L) (hy : y ≠ 0) : 1 ≤ ‖y‖ := by
      by_contra! hn
      have he := gamma_le (norm_pos_iff.mpr hy) hn
      rw [h] at he
      exact ENNReal.ofReal_lt_top.not_ge he
    refine le_antisymm ?_ (hmin _ hx)
    simpa only [norm_inv, one_le_inv₀ (norm_pos_iff.mpr hx)] using hmin _ (inv_ne_zero hx)
  · intro h
    refine top_unique (le_iInf fun x => le_iInf fun hp => le_iInf fun hx => ?_)
    exact (hx.ne (h x (norm_pos_iff.mp hp))).elim

namespace Bounded.Mesh
variable {I : Type} {K : I → Type} [∀ i, Field (K i)]
  {v : ∀ i, AbsoluteValue (K i) ℝ} {u : Ultrafilter I} {d e : I → ℝ} (h : Mesh v u d e)
include h

private lemma size_limit (hf : gamma (H v u) ≠ ∞) :
    Tendsto e u (𝓝 (gamma (H v u)).toReal) := by
  have hd : Tendsto d u (𝓝 (gamma (H v u)).toReal) :=
    ((ENNReal.tendsto_toReal hf).comp (gamma_limit h)).congr fun i =>
      ENNReal.toReal_ofReal (h.nonneg i)
  simpa only [sub_add_cancel, zero_add] using h.error.add hd

/-- Vanishing mesh realizes *every* real log size in one residue field. -/
theorem dense (h0 : gamma (H v u) = 0) : logs (H v u) = Set.univ := by
  have he := h.size_limit (h0 ▸ ENNReal.zero_ne_top)
  rw [h0, ENNReal.toReal_zero] at he
  have realize (t : ℝ) (ht : 0 < t) : -t ∈ logs (H v u) := by
    choose x hx hx' using fun i => round_log (v i) (h.pos i) ht (h.realize i)
    let y : bounded v := ⟨x, Real.exp (-t), hx'⟩
    have hs : Tendsto (fun i => Real.exp (-(t + e i))) u (𝓝 (Real.exp (-t))) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := t)).add he).neg.rexp
    have hy : ‖specialize v u y‖ = Real.exp (-t) := tendsto_nhds_unique
      (specialize_lim v u y) (hs.squeeze' tendsto_const_nhds (.of_forall hx) (.of_forall hx'))
    exact ⟨_,norm_ne_zero_iff.mp (hy.symm ▸ (Real.exp_pos _).ne'),by rw [hy,Real.log_exp]⟩
  apply Set.eq_univ_of_forall
  intro t
  rcases lt_trichotomy t 0 with ht|ht|ht
  · simpa only [neg_neg] using realize (-t) (neg_pos.mpr ht)
  · exact ⟨1, one_ne_zero, by simp [ht]⟩
  obtain ⟨x,hx,he⟩ := realize t ht
  exact ⟨x⁻¹, inv_ne_zero hx, by rw [norm_inv,Real.log_inv,he,neg_neg]⟩

/-- At a positive finite mesh, the value group is exactly γℤ. -/
theorem discrete (h0 : gamma (H v u) ≠ 0) (hf : gamma (H v u) ≠ ∞) :
    logs (H v u) = Set.range (fun n : ℤ => (n : ℝ) * (gamma (H v u)).toReal) := by
  let g := (gamma (H v u)).toReal
  have hg : 0 < g := ENNReal.toReal_pos h0 hf
  choose a ha using h.realize
  let z : bounded v := ⟨a,1,fun i => (ha i).trans_le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.pos i).le))⟩
  let y := specialize v u z
  have hy : ‖y‖ = Real.exp (-g) :=
    tendsto_nhds_unique (specialize_lim v u z)
      ((h.size_limit hf).neg.rexp.congr fun i => (ha i).symm)
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne (Real.exp_pos _).ne')
  have hl : Real.log ‖y‖ = -g := by rw [hy,Real.log_exp]
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    let n := ⌈Real.log ‖x‖ / g⌉
    refine ⟨n, ?_⟩
    have hu : Real.log ‖x‖ ≤ n * g := (div_le_iff₀ hg).mp (Int.le_ceil _)
    apply le_antisymm _ hu
    by_contra! ht
    have hs := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log ‖x‖ / g)) hg
    rw [add_mul,div_mul_cancel₀ _ hg.ne',one_mul] at hs
    let w := x * y ^ n
    have hw : 0 < ‖w‖ := norm_pos_iff.mpr (mul_ne_zero hx (zpow_ne_zero _ hn))
    have he : Real.log ‖w‖ = Real.log ‖x‖ - n * g := by
      rw [show w = x * y ^ n from rfl, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx)
        (norm_ne_zero_iff.mpr (zpow_ne_zero _ hn)), norm_zpow,Real.log_zpow,hl,mul_neg,sub_eq_add_neg]
    have hd : Real.log ‖w‖ < 0 := he.trans_lt (sub_neg.mpr ht)
    have hk : ‖w‖ < 1 := (Real.log_neg_iff hw).mp hd
    have hb : g ≤ -Real.log ‖w‖ := by
      simpa only [ENNReal.toReal_ofReal (neg_nonneg.mpr hd.le)] using
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (gamma_le hw hk)
    rw [he] at hb
    change (n : ℝ)*g < _ at hs
    linarith
  · rintro ⟨n,rfl⟩
    exact ⟨y ^ (-n), zpow_ne_zero _ hn, by rw [norm_zpow,Real.log_zpow,hl,Int.cast_neg,neg_mul_neg]⟩

end Bounded.Mesh
end VojtaGVF

end Values
