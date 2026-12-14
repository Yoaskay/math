module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Unbundled.IsPowMulFaithful
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Filter Topology

section Spectrum
/-!
§2. The bounded product, with its actual bounded multiplicative seminorms.
All fields and all absolute values may vary. No nontriviality or completeness
of the absolute values is needed for the identification of the spectrum.
-/

namespace VojtaGVF

variable {I : Type} {K : I → Type} [∀ i, Field (K i)]
  (v : ∀ i, AbsoluteValue (K i) ℝ)

/-- The ring of uniformly bounded sections. -/
def bounded : Subring (∀ i, K i) where
  carrier := {x | ∃ C : ℝ, ∀ i, v i (x i) ≤ C}
  zero_mem' := ⟨0, fun i => by simp⟩
  one_mem' := ⟨1, fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c+d, fun i => ((v i).add_le _ _).trans (add_le_add (hc i) (hd i))⟩
  neg_mem' := by
    rintro x ⟨c, hc⟩
    exact ⟨c, fun i => by simpa using hc i⟩
  mul_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c*d, fun i => ?_⟩
    rw [Pi.mul_apply, map_mul]
    exact mul_le_mul (hc i) (hd i) ((v i).nonneg _) (((v i).nonneg _).trans (hc i))

namespace Bounded

/-- The contractivity condition is written without choosing a supremum. -/
def Spectrum :=
  {p : MulRingSeminorm (bounded v) // ∀ x C, (∀ i, v i (x.val i) ≤ C) → p x ≤ C}

variable {v}

def ev (p : Spectrum v) : bounded v → ℝ := p.val

instance : TopologicalSpace (Spectrum v) := TopologicalSpace.induced ev inferInstance

instance : T2Space (Spectrum v) :=
  (show IsEmbedding (ev (v := v)) from
    ⟨⟨rfl⟩, fun _ _ h => Subtype.ext (MulRingSeminorm.ext (congrFun h))⟩).t2Space

/-- A single continuous extension gives all the ultralimits of a section. -/
def value (x : bounded v) (u : Ultrafilter I) : ℝ :=
  let f : I → Set.Icc 0 x.prop.choose :=
    fun i => ⟨v i (x.val i), (v i).nonneg _, x.prop.choose_spec i⟩
  (Ultrafilter.extend f u).val

theorem continuous_value (x : bounded v) : Continuous (value x) :=
  continuous_subtype_val.comp (continuous_ultrafilter_extend _)

theorem value_lim (x : bounded v) (u : Ultrafilter I) :
    Tendsto (fun i => v i (x.val i)) u (𝓝 (value x u)) := by
  let f : I → Set.Icc 0 x.prop.choose :=
    fun i => ⟨v i (x.val i), (v i).nonneg _, x.prop.choose_spec i⟩
  exact (continuous_subtype_val.tendsto _).comp
    (show Tendsto f u (𝓝 (Ultrafilter.extend f u)) from ultrafilter_extend_eq_iff.mp rfl)

variable (v)

def point (u : Ultrafilter I) : Spectrum v where
  val :=
    { toFun := fun x => value x u
      map_zero' := tendsto_nhds_unique (value_lim _ u)
        (tendsto_const_nhds.congr fun i => (map_zero (v i)).symm)
      map_one' := tendsto_nhds_unique (value_lim _ u)
        (tendsto_const_nhds.congr fun i => (map_one (v i)).symm)
      map_mul' := fun x y => tendsto_nhds_unique (value_lim _ u)
        (((value_lim x u).mul (value_lim y u)).congr fun i => (map_mul (v i) _ _).symm)
      add_le' := fun x y => le_of_tendsto_of_tendsto' (value_lim _ u)
        ((value_lim x u).add (value_lim y u)) (fun i => (v i).add_le _ _)
      neg' := fun x => tendsto_nhds_unique (value_lim _ u)
        ((value_lim x u).congr fun i => (map_neg_eq_map (v i) _).symm) }
  property := fun x _ h => le_of_tendsto (value_lim x u) (.of_forall h)

open scoped Classical in
def idemp (s : Set I) : bounded v :=
  ⟨fun i => if i ∈ s then 1 else 0, 1, fun i => by by_cases h : i ∈ s <;> simp [h]⟩

@[simp] theorem idemp_apply (s : Set I) (i : I) [Decidable (i ∈ s)] :
    (idemp v s).val i = if i ∈ s then 1 else 0 := by
  by_cases h : i ∈ s <;> simp [idemp, h]

lemma idemp_inter (s t : Set I) :
    idemp v (s ∩ t) = idemp v s * idemp v t := by
  classical
  ext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

lemma idemp_compl (s : Set I) : idemp v sᶜ + idemp v s = 1 := by
  classical
  ext i
  by_cases hs : i ∈ s <;> simp [hs]

variable {v}

theorem point_idemp (u : Ultrafilter I) (s : Set I) :
    (point v u).val (idemp v s) = 1 ↔ s ∈ u := by
  classical
  have hh := value_lim (idemp v s) u
  constructor
  · intro h
    by_contra hs
    have hz : value (idemp v s) u = 0 := by
      refine tendsto_nhds_unique hh (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr hs] with i hi
      simp [show i ∉ s from hi]
    exact zero_ne_one (hz.symm.trans h)
  · intro h
    refine tendsto_nhds_unique hh (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with i hi
    simp [hi]

private theorem detects (p : Spectrum v) :
    ∃ u : Ultrafilter I, ∀ s ∈ u, p.val (idemp v s) = 1 := by
  classical
  let f : Filter I :=
    { sets := {s | p.val (idemp v s) ≠ 0}
      univ_sets := by
        have e : idemp v Set.univ = 1 := by ext i; simp
        change p.val (idemp v Set.univ) ≠ 0
        simp [e]
      sets_of_superset := by
        intro s t hs h hzero
        apply hs
        rw [← Set.inter_eq_self_of_subset_left h, idemp_inter, map_mul]
        exact mul_eq_zero_of_right _ hzero
      inter_sets := by
        intro s t hs ht
        change p.val (idemp v (s ∩ t)) ≠ 0
        rw [idemp_inter, map_mul]
        exact mul_ne_zero hs ht }
  have : f.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    have e : idemp v ∅ = 0 := by ext i; simp
    show ¬ p.val (idemp v ∅) ≠ 0
    simp [e]
  refine ⟨Ultrafilter.of f, fun s hs => ?_⟩
  have h : p.val (idemp v s) ≠ 0 := by
    intro hz
    have hc : sᶜ ∈ f := by
      show p.val (idemp v sᶜ) ≠ 0
      intro hc
      have hle := map_add_le_add p.val (idemp v sᶜ) (idemp v s)
      rw [idemp_compl, map_one, hc, hz, add_zero] at hle
      exact one_pos.not_ge hle
    exact (Ultrafilter.compl_mem_iff_notMem.mp (Ultrafilter.of_le f hc)) hs
  apply mul_left_cancel₀ h
  rw [mul_one, ← map_mul, ← idemp_inter, Set.inter_self]

/-- Invert only on the region where the section is separated from zero. -/
theorem local_inverse (x : bounded v) {b : ℝ} (hb : 0 < b) :
    ∃ y : bounded v, x * y = idemp v {i | b ≤ v i (x.val i)} ∧
      ∀ i, v i (y.val i) ≤ b⁻¹ := by
  classical
  let y := fun i => if b ≤ v i (x.val i) then (x.val i)⁻¹ else 0
  have hy (i) : v i (y i) ≤ b⁻¹ := by
    dsimp only [y]
    split
    next hi => rw [map_inv₀]; exact (inv_le_inv₀ (hb.trans_le hi) hb).mpr hi
    next => rw [map_zero]; exact inv_nonneg.mpr hb.le
  refine ⟨⟨y, b⁻¹, hy⟩, ?_, hy⟩
  ext i
  change x.val i * y i = _
  simp only [idemp_apply, Set.mem_ofPred_eq, y]
  split
  next hi => exact mul_inv_cancel₀ ((v i).ne_zero_iff.mp (hb.trans_le hi).ne')
  next => exact mul_zero _

theorem point_surjective (v : ∀ i, AbsoluteValue (K i) ℝ) :
    Function.Surjective (point v) := by
  classical
  intro p
  obtain ⟨u, hu⟩ := detects p
  refine ⟨u, Subtype.ext (MulRingSeminorm.ext fun x => ?_)⟩
  have hn : 0 ≤ p.val x := apply_nonneg _ _
  change value x u = _
  have hl := value_lim x u
  apply le_antisymm
  · by_contra! h
    obtain ⟨b,hb,hb'⟩ := exists_between h
    have hpos := hn.trans_lt hb
    obtain ⟨y, he, hy⟩ := local_inverse x hpos
    have hs : {i | b ≤ v i (x.val i)} ∈ u := hl.eventually (le_mem_nhds hb')
    have h₁ := hu _ hs
    rw [← he, map_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (p.prop y _ hy) hn
    rw [h₁, ← div_eq_mul_inv, one_le_div hpos] at h₂
    exact hb.not_ge h₂
  · by_contra! h
    obtain ⟨b,hb,hb'⟩ := exists_between h
    have hpos := (ge_of_tendsto' hl (fun i => (v i).nonneg _)).trans_lt hb
    let s := {i | v i (x.val i) ≤ b}
    have hs : s ∈ u := hl.eventually (ge_mem_nhds hb)
    apply hb'.not_ge
    conv_lhs => rw [← one_mul (p.val x), ← hu s hs, ← map_mul]
    apply p.prop
    intro i
    change v i ((idemp v s).val i * x.val i) ≤ b
    rw [idemp_apply]
    split
    next hi => rw [one_mul]; exact hi
    next => rw [zero_mul, map_zero]; exact hpos.le

theorem point_injective (v : ∀ i, AbsoluteValue (K i) ℝ) : Function.Injective (point v) := by
  intro u w h
  apply Ultrafilter.eq_of_le
  intro s hs
  exact (point_idemp (v := v) u s).mp (h.symm ▸ (point_idemp (v := v) w s).mpr hs)

theorem continuous_point (v : ∀ i, AbsoluteValue (K i) ℝ) : Continuous (point v) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun x => continuous_value x

/-- Proposition 2.1, topological part. The topology on the right is pointwise
convergence on the whole bounded product. -/
def spectrumHomeomorph (v : ∀ i, AbsoluteValue (K i) ℝ) :
    Ultrafilter I ≃ₜ Spectrum v :=
  (Equiv.ofBijective _ ⟨point_injective v, point_surjective v⟩).toHomeomorphOfContinuousClosed
    (continuous_point v) (continuous_point v).isClosedMap

theorem spectrum_eval (u : Ultrafilter I) (x : bounded v) :
    Tendsto (fun i => v i (x.val i)) u (𝓝 ((spectrumHomeomorph v u).val x)) :=
  value_lim x u

end Bounded
end VojtaGVF

end Spectrum

section Banach
namespace VojtaGVF.Bounded
variable {I : Type} [Nonempty I]

section
variable {K : I → Type} [∀ i, Field (K i)] {v : ∀ i, AbsoluteValue (K i) ℝ}

def supSize (x : bounded v) : ℝ := ⨆ i, v i (x.val i)

omit [Nonempty I] in
theorem component_le (x : bounded v) (i : I) : v i (x.val i) ≤ supSize x :=
  le_ciSup (f := fun i => v i (x.val i)) ⟨x.prop.choose,Set.forall_mem_range.mpr x.prop.choose_spec⟩ i

theorem sup_le (x : bounded v) {C : ℝ} (h : ∀ i, v i (x.val i) ≤ C) : supSize x ≤ C :=
  ciSup_le h

theorem sup_nonneg (x : bounded v) : 0 ≤ supSize x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ((v i).nonneg _).trans (component_le x i)

/-- The uniform norm on the ring of bounded sections. -/
def supNorm (v : ∀ i, AbsoluteValue (K i) ℝ) : RingNorm (bounded v) where
  toFun := supSize
  map_zero' := le_antisymm (sup_le _ (fun i => (map_zero _).le)) (sup_nonneg _)
  add_le' x y := sup_le _ fun i =>
    ((v i).add_le (x.val i) (y.val i)).trans (add_le_add (component_le x i) (component_le y i))
  neg' x := by
    apply le_antisymm (sup_le _ (fun i => ((v i).map_neg (x.val i)).trans_le (component_le x i)))
    exact sup_le _ fun i => ((v i).map_neg (x.val i)).symm.trans_le (component_le (-x) i)
  mul_le' x y := sup_le _ fun i =>
    (map_mul (v i) (x.val i) (y.val i)).trans_le
      (mul_le_mul (component_le x i) (component_le y i) ((v i).nonneg _) (sup_nonneg _))
  eq_zero_of_map_eq_zero' x h := by
    apply Subtype.ext
    funext i
    exact (v i).eq_zero.mp (le_antisymm ((component_le x i).trans_eq h) ((v i).nonneg _))

scoped instance normed (v : ∀ i, AbsoluteValue (K i) ℝ) : NormedCommRing (bounded v) :=
  { (supNorm v).toNormedRing, (inferInstance : CommRing (bounded v)) with }

/-- The topology here is the uniform topology, not the subspace topology of
the unrestricted product. Keep these instances scoped. -/
scoped instance (priority := 2000) uniform (v : ∀ i, AbsoluteValue (K i) ℝ) :
    UniformSpace (bounded v) := PseudoMetricSpace.toUniformSpace

scoped instance (priority := 2000) topology (v : ∀ i, AbsoluteValue (K i) ℝ) :
    TopologicalSpace (bounded v) := UniformSpace.toTopologicalSpace

theorem norm_eq (x : bounded v) : ‖x‖ = ⨆ i, v i (x.val i) := rfl

theorem contractive_iff (p : MulRingSeminorm (bounded v)) :
    (∀ x C, (∀ i, v i (x.val i) ≤ C) → p x ≤ C) ↔ ∀ x, p x ≤ ‖x‖ :=
  ⟨fun h x => h x _ (component_le x), fun h x _ hx => (h x).trans (sup_le x hx)⟩

/-- The alternative definition of the Berkovich spectrum using
an unspecified positive bound gives exactly the same seminorms. -/
theorem bounded_iff (p : MulRingSeminorm (bounded v)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x, p x ≤ C * ‖x‖) ↔
      ∀ x C, (∀ i, v i (x.val i) ≤ C) → p x ≤ C := by
  rw [contractive_iff]
  constructor
  · intro h x
    exact contraction_of_isPowMul_of_boundedWrt (supNorm v) (nβ := ⇑p)
      (fun a _ _ => map_pow p a _) (f := RingHom.id _) h x
  · exact fun h => ⟨1,one_pos,fun x => (h x).trans_eq (one_mul _).symm⟩

end

section
variable (K : I → Type) [∀ i, NormedField (K i)]

abbrev norms := fun i => NormedField.toAbsoluteValue (K i)

theorem component_dist (x y : bounded (norms K)) (i : I) :
    dist (x.val i) (y.val i) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact component_le (x-y) i

/-- In particular the product of the completed scaled place fields used in
§2 is a complete normed commutative ring. -/
theorem complete [∀ i, CompleteSpace (K i)] :
    CompleteSpace (bounded (norms K)) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have h (i : I) : CauchySeq (fun n => (x n).val i) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
    exact ⟨N, fun m hm n hn => (component_dist _ _ _ _).trans_lt (hN m hm n hn)⟩
  choose y hy using fun i => cauchySeq_tendsto_of_complete (h i)
  have uniform (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ i, dist ((x m).val i) (y i) ≤ ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
    refine ⟨N,fun m hm i => le_of_tendsto (tendsto_const_nhds.dist (hy i)) ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (component_dist _ _ _ _).trans (hN m hm n hn).le
  obtain ⟨N,hN⟩ := uniform 1 one_pos
  have b (i) : ‖y i‖ ≤ ‖x N‖ + 1 := by
    have hi : ‖(x N).val i‖ ≤ ‖x N‖ := component_le (x N) i
    have hd := abs_norm_sub_norm_le ((x N).val i) (y i)
    have ht := hN N le_rfl i
    rw [dist_eq_norm] at ht
    linarith [neg_le_abs (‖(x N).val i‖ - ‖y i‖)]
  let z : bounded (norms K) := ⟨y,_,b⟩
  refine ⟨z,Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := uniform _ (half_pos hε)
  refine ⟨M,fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact (sup_le (x m - z) fun i => by
    have hi := hM m hm i
    rw [dist_eq_norm] at hi
    exact hi).trans_lt (half_lt_self hε)

end
end VojtaGVF.Bounded

end Banach
