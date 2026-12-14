module

public import VojtaGVF.Realization
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

section LinearSystem
namespace VojtaGVF.LinearSystem
open Adelic Projective Joint
variable {M E I J : Type} [Field M] [Field E] [Algebra M E] [Fintype I] [Fintype J]
  {x : I → E} {y : J → E}

/-!
Evaluate sections in a common frame at a point. Their span over the small
coefficient field is a subspace of the field of the point. Products of
subspaces implement tensor products of sections. This formulation allows
the certificates below to hold modulo the ideal of the variety.
-/

abbrev space (M : Type) [Field M] [Algebra M E] (x : I → E) :=
  Submodule.span M (Set.range x)

def BoundedScalars (M : Type) [Field M] [Algebra M E] (v : AbsoluteValue E ℝ) :=
  ∀ c : M, v (algebraMap M E c) ≤ 1

structure Gauge (v : AbsoluteValue E ℝ) (P : Submodule M E) (r : ℝ) : Prop where
  upper : ∀ t ∈ P, v t ≤ r
  attained : ∃ t ∈ P, v t = r

namespace Gauge
variable {v : AbsoluteValue E ℝ} {P Q : Submodule M E} {r s : ℝ}

theorem nonneg (h : Gauge v P r) : 0 ≤ r :=
  (v.nonneg 0).trans (h.upper 0 (zero_mem P))

theorem mono (h : Gauge v P r) (g : Gauge v Q s) (e : P ≤ Q) : r ≤ s := by
  obtain ⟨a,ha,he⟩ := h.attained
  exact he.ge.trans (g.upper a (e ha))

theorem of_tuple (hv : IsNonarchimedean v) (hc : BoundedScalars M v) (hx : x ≠ 0) :
    Gauge v (space M x) (normMax v x) := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp hx
  have : Nonempty I := ⟨i⟩
  constructor
  · intro t ht
    induction ht using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact le_ciSup (Set.finite_range (fun k => v (x k))).bddAbove j
    | zero => simpa using (pos v hx).le
    | add a b _ _ ha hb => exact (hv a b).trans (max_le ha hb)
    | smul a b _ hb =>
      rw [Algebra.smul_def,map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (hc a)).trans hb
  · obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun k => v (x k))
    exact ⟨x j, Submodule.subset_span (Set.mem_range_self _),hj⟩

theorem mul (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    (h : Gauge v P r) (g : Gauge v Q s) : Gauge v (P*Q) (r*s) := by
  let B : Submodule M E :=
    { carrier := {t | v t ≤ r*s}
      zero_mem' := by simpa using mul_nonneg h.nonneg g.nonneg
      add_mem' := fun ha hb => (hv _ _).trans (max_le ha hb)
      smul_mem' := by
        intro a b hb
        change v (a • b) ≤ _
        rw [Algebra.smul_def,map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) (hc a)).trans hb }
  have le : P * Q ≤ B := Submodule.mul_le.mpr fun a ha b hb =>
    (map_mul v a b).trans_le (mul_le_mul (h.upper _ ha) (g.upper _ hb) (v.nonneg _) h.nonneg)
  obtain ⟨a,ha,ea⟩ := h.attained
  obtain ⟨b,hb,eb⟩ := g.attained
  exact ⟨fun _ h => le h, a*b, Submodule.mul_mem_mul ha hb, by rw [map_mul,ea,eb]⟩

theorem pow (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    (h : Gauge v P r) (d : ℕ) : Gauge v (P^d) (r^d) := by
  induction d with
  | zero =>
    rw [pow_zero,pow_zero]
    refine ⟨fun a ha => ?_,1, Submodule.one_le.mp le_rfl,map_one _⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp ha
    exact hc c
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hv hc h

end Gauge

variable {v : AbsoluteValue E ℝ}

/-- Degree-d representatives and the homogeneous ideal-membership
certificate for the reverse estimate. -/
def Generated (M : Type) [Field M] [Algebra M E] (x : I → E) (d : ℕ) (y : J → E) :=
  space M y ≤ space M x ^ d ∧
  ∀ i, ∃ m : ℕ, x i ^ (m+d) ∈ space M x ^ m * space M y

theorem local_upper (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    (hx : x ≠ 0) (hy : y ≠ 0) {d : ℕ} (h : space M y ≤ space M x ^ d) :
    logMax v y ≤ d * logMax v x := by
  have hl := (Gauge.of_tuple hv hc hy).mono ((Gauge.of_tuple hv hc hx).pow hv hc d) h
  simpa only [Real.log_pow,logMax,normMax] using Real.log_le_log (pos v hy) hl

theorem local_eq (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    (hx : x ≠ 0) (hy : y ≠ 0) {d : ℕ} (h : Generated M x d y) :
    logMax v y = d * logMax v x := by
  refine (local_upper hv hc hx hy h.1).antisymm ?_
  obtain ⟨i,_⟩ := Function.ne_iff.mp hx
  have : Nonempty I := ⟨i⟩
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  obtain ⟨m,hm⟩ := h.2 k
  have gx := Gauge.of_tuple hv hc hx
  have hl := ((gx.pow hv hc m).mul hv hc (Gauge.of_tuple hv hc hy)).upper _ hm
  change v (x k) = normMax v x at hk
  rw [map_pow,hk,pow_add] at hl
  have hk := Real.log_le_log (pow_pos (pos v hx) d)
    (le_of_mul_le_mul_left hl (pow_pos (pos v hx) _))
  simpa only [Real.log_pow,logMax,normMax] using hk

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
  [Countable E] (A : System u H φ)

def SmallBase (M : Type) [Field M] [Algebra M E] (A : System u H φ) :=
  ∀ c : M, φ (algebraMap M E c) ∈ Sequences.small A.growth

theorem ae_scalars (h : SmallBase M A) :
    ∀ᵐ v ∂A.D.μ, BoundedScalars M (A.abs v) := by
  filter_upwards [A.units] with v hv c
  by_cases he : algebraMap M E c = 0
  · rw [he,map_zero]; exact zero_le_one
  exact (hv _ he (h c)).le

def ht (x : I → E) := ∫ v, logMax (A.abs v) x ∂A.D.μ

theorem height_lim (hx : x ≠ 0) {X : I → ∀ i, F i} (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) :
    Tendsto (fun i => projectiveHeight (fun j => X j i) / H i) u (𝓝 (ht A x)) :=
  (A.heights hx hX).2

theorem integrable (hx : x ≠ 0) : Integrable (fun v => logMax (A.abs v) x) A.D.μ :=
  (A.heights hx (X := fun i => (φ (x i)).rep) (fun _ => Ultrafield.mk_rep _)).1

theorem height_upper (h : SmallBase M A) (hx : x ≠ 0) (hy : y ≠ 0) {d : ℕ}
    (hxy : space M y ≤ space M x ^ d) :
    ht A y ≤ d * ht A x := by
  unfold ht
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable A hy) ((integrable A hx).const_mul _) ?_
  filter_upwards [ae_scalars A h] with v hv
  exact local_upper (A.nonarch v) hv hx hy hxy

theorem height_eq (h : SmallBase M A) (hx : x ≠ 0) (hy : y ≠ 0) {d : ℕ}
    (hxy : Generated M x d y) : ht A y = d * ht A x := by
  unfold ht
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_scalars A h] with v hv
  exact local_eq (A.nonarch v) hv hx hy hxy

/-- Compatibility with the tuple-height normalization, including embeddings
into the full field of bounded-height sequences. -/
theorem ht_eq_raw {hh : Tendsto H u atTop} (e : E →+* Global.L F hh)
    (S : System u H ((Ultrafield.bddHeight hh).subtype.comp e)) (hx : x ≠ 0) :
    ht S x = Global.raw hh (e ∘ x) :=
  tendsto_nhds_unique
    (height_lim S hx (X := fun i => (e (x i)).val.rep) (fun _ => Ultrafield.mk_rep _))
    (Global.raw_limit hh _)

omit [Fintype I] [Fintype J] [Countable E] in
theorem products_ne_zero (hx : x ≠ 0) (hy : y ≠ 0) : Global.products x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  exact fun he => mul_ne_zero hi hj (congrFun he (i,j))

open scoped Pointwise in
omit [Fintype I] [Fintype J] [Countable E] in
theorem space_products (M : Type) [Field M] [Algebra M E] (x : I → E) (y : J → E) :
    space M (Global.products x y) = space M x * space M y := by
  unfold space
  rw [Submodule.span_mul_span]
  congr 1
  ext t
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨x i, Set.mem_range_self _, y j, Set.mem_range_self _, rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩

omit [Countable E] in
theorem local_products (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    logMax v (Global.products x y) = logMax v x + logMax v y := by
  have a := Gauge.of_tuple hv hc (products_ne_zero hx hy)
  rw [space_products] at a
  have b := (Gauge.of_tuple hv hc hx).mul hv hc (Gauge.of_tuple hv hc hy)
  have he := (a.mono b le_rfl).antisymm (b.mono a le_rfl)
  change Real.log (normMax v _) = _
  rw [he,Real.log_mul (pos v hx).ne' (pos v hy).ne']
  rfl

theorem height_products (h : SmallBase M A) (hx : x ≠ 0) (hy : y ≠ 0) :
    ht A (Global.products x y) = ht A x + ht A y := by
  unfold ht
  rw [← integral_add (integrable A hx) (integrable A hy)]
  apply integral_congr_ae
  filter_upwards [ae_scalars A h] with v hv
  exact local_products (A.nonarch v) hv hx hy

variable {B C : Type} [Fintype B] [Fintype C] {z : B → E} {t : C → E}

/-- Compare two systems after multiplying both by a common generating
tuple for the complementary line bundle. -/
theorem comparison (h : SmallBase M A) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht' : t ≠ 0)
    {d : ℕ} (hyt : Generated M x d (Global.products y t))
    (hzt : Generated M x d (Global.products z t)) : ht A y = ht A z := by
  apply add_right_cancel (b := ht A t)
  rw [← height_products A h hy ht', ← height_products A h hz ht',
    height_eq A h hx (products_ne_zero hy ht') hyt,
    height_eq A h hx (products_ne_zero hz ht') hzt]

end VojtaGVF.LinearSystem

end LinearSystem

section Contact
namespace VojtaGVF
open Adelic Projective Joint

variable {ι E : Type} {F : ι → Type} [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
  {L : ArithmeticLimit u H F φ} {c d : Site F → ℝ} {l m : L.V → ℝ}

/-- On the positive set of a logarithmic test the cutoff is exactly the
ambient step. In particular it is unchanged by a positive multiplicity. -/
theorem Joint.Test.cut_eq (h : Test L c l) (v : L.V) :
    cutoff (l v) (gap L v) = if 0 < l v then (gap L v).toReal else 0 := by
  split
  next hv =>
    have he : ENNReal.ofReal (cutoff (l v) (gap L v)) = gap L v := by
      refine tendsto_nhds_unique (ENNReal.tendsto_ofReal (h.truncated.lim v))
        ((gap_limit L v).congr' ?_)
      filter_upwards [(h.lim v).eventually (lt_mem_nhds hv)] with z hz
      have hz' := (div_pos_iff_of_pos_right (L.scl_pos z)).mp hz
      rw [once,ite_eq_left hz']
    exact (ENNReal.toReal_ofReal ENNReal.toReal_nonneg).symm.trans (congrArg ENNReal.toReal he)
  next hv => simp [cutoff,ENNReal.ofReal_of_nonpos (le_of_not_gt hv)]

theorem Joint.Test.support_mono (h : Test L c l) (g : Test L d m)
    (hs : ∀ᵐ v ∂L.G.μ, 0 < l v → 0 < m v) :
    (∫ v, cutoff (l v) (gap L v) ∂L.G.μ) ≤ ∫ v, cutoff (m v) (gap L v) ∂L.G.μ := by
  refine integral_mono_ae h.truncated.integral.1 g.truncated.integral.1 ?_
  filter_upwards [hs] with v hv
  rw [h.cut_eq]
  split
  · next h' => rw [g.cut_eq,ite_eq_left (hv h')]
  · exact ENNReal.toReal_nonneg

namespace LinearSystem

variable {M I J B C : Type} [Field M] [Algebra M E]
  [Fintype I] [Fintype J] [Fintype B] [Fintype C] [Countable E]
  {x : I → E} {y : J → E} {z : B → E} {t : C → E} (A : System u H φ)

/-- x gives a local frame via a maximal section. The entries of y
are the equations in this system, for example the canonical section
of an effective divisor times a generating tuple. -/
def count (x : I → E) (y : J → E) :=
  ∫ v, cutoff (logMax (A.abs v) x - logMax (A.abs v) y) (gap A.asLimit v) ∂A.D.μ

theorem count_lim (hx : x ≠ 0) (hy : y ≠ 0)
    {X : I → ∀ i, F i} {Y : J → ∀ i, F i}
    (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) (hY : ∀ j, Ultrafield.mk (Y j) = φ (y j)) :
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight *
      once w (logMax w.abv (fun j => X j i) - logMax w.abv (fun j => Y j i))) / H i) u
      (𝓝 (count A x y)) :=
  (countIntegral ((logMaxTest A.asLimit hx hX).sub (logMaxTest A.asLimit hy hY))).2

/-- A homogeneous ideal-membership certificate. Cross multiplication
allows two different ambient bundles and frames. -/
def SupportLe (M : Type) [Field M] [Algebra M E]
    (x : I → E) (y : J → E) (z : B → E) (t : C → E) :=
  ∃ n : ℕ, space M x * space M t ^ n ≤ space M y * space M z ^ n

omit [Countable E] in
theorem local_support {v : AbsoluteValue E ℝ} (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht' : t ≠ 0)
    (h : SupportLe M x y z t) (hp : 0 < logMax v x - logMax v y) :
    0 < logMax v z - logMax v t := by
  obtain ⟨n,hn⟩ := h
  have le := ((Gauge.of_tuple hv hc hx).mul hv hc ((Gauge.of_tuple hv hc ht').pow hv hc n)).mono
    ((Gauge.of_tuple hv hc hy).mul hv hc ((Gauge.of_tuple hv hc hz).pow hv hc n)) hn
  have he := Real.log_le_log (mul_pos (pos v hx) (pow_pos (pos v ht') _)) le
  rw [Real.log_mul (pos v hx).ne' (pow_pos (pos v ht') _).ne',
    Real.log_mul (pos v hy).ne' (pow_pos (pos v hz) _).ne',Real.log_pow,Real.log_pow] at he
  change logMax v x + n * logMax v t ≤ logMax v y + n * logMax v z at he
  by_contra! h'
  linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mp h') (Nat.cast_nonneg (α := ℝ) n)]

theorem count_mono (hc : SmallBase M A)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht' : t ≠ 0) (h : SupportLe M x y z t) :
    count A x y ≤ count A z t := by
  have g {D : Type} [Fintype D] {a : D → E} (ha : a ≠ 0) :=
    logMaxTest A.asLimit ha (X := fun i => (φ (a i)).rep) (fun _ => Ultrafield.mk_rep _)
  exact ((g hx).sub (g hy)).support_mono ((g hz).sub (g ht'))
    ((ae_scalars A hc).mono fun v hv => local_support (A.nonarch v) hv hx hy hz ht' h)

theorem count_eq (hc : SmallBase M A)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht' : t ≠ 0)
    (h : SupportLe M x y z t) (g : SupportLe M z t x y) :
    count A x y = count A z t :=
  (count_mono A hc hx hy hz ht' h).antisymm (count_mono A hc hz ht' hx hy g)

theorem effective (hc : SmallBase M A) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : space M y ≤ space M x) :
    ∀ᵐ v ∂A.D.μ, 0 ≤ logMax (A.abs v) x - logMax (A.abs v) y := by
  filter_upwards [ae_scalars A hc] with v hv
  have he := (Gauge.of_tuple (A.nonarch v) hv hy).mono (Gauge.of_tuple (A.nonarch v) hv hx) h
  exact sub_nonneg.mpr (Real.log_le_log (pos _ hy) he)

/-- Even if the chosen representatives give negative local differences
at some stages, the positive parts have the asserted normalized limit.
One may discard the infinite and bad places for the upper bound. -/
theorem multiplicity_lim_of_nonneg (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : ∀ᵐ v ∂A.D.μ, 0 ≤ logMax (A.abs v) x - logMax (A.abs v) y)
    {X : I → ∀ i, F i} {Y : J → ∀ i, F i}
    (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) (hY : ∀ j, Ultrafield.mk (Y j) = φ (y j)) :
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight *
      max 0 (logMax w.abv (fun j => X j i) - logMax w.abv (fun j => Y j i))) / H i) u
      (𝓝 (ht A x - ht A y)) := by
  have g := (logMaxTest A.asLimit hx hX).sub (logMaxTest A.asLimit hy hY)
  have he : (∫ v, max 0 (logMax (A.abs v) x - logMax (A.abs v) y) ∂A.D.μ) =
      ht A x - ht A y := by
    unfold ht
    rw [← integral_sub (integrable A hx) (integrable A hy)]
    exact integral_congr_ae ((hn).mono fun _ hv => max_eq_right hv)
  rw [← he]
  exact ((Test.zero A.asLimit).max g).integral.2

theorem count_le_of_nonneg (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : ∀ᵐ v ∂A.D.μ, 0 ≤ logMax (A.abs v) x - logMax (A.abs v) y) :
    count A x y ≤ ht A x - ht A y := by
  have g {D : Type} [Fintype D] {a : D → E} (ha : a ≠ 0) :=
    logMaxTest A.asLimit ha (X := fun i => (φ (a i)).rep) (fun _ => Ultrafield.mk_rep _)
  unfold count ht
  rw [← integral_sub (integrable A hx) (integrable A hy)]
  refine integral_mono_ae (countIntegral ((g hx).sub (g hy))).1
    ((integrable A hx).sub (integrable A hy)) ?_
  filter_upwards [hn] with v hv
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
    (ENNReal.toReal_ofReal hv)

theorem multiplicity_lim (hc : SmallBase M A) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : space M y ≤ space M x)
    {X : I → ∀ i, F i} {Y : J → ∀ i, F i}
    (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) (hY : ∀ j, Ultrafield.mk (Y j) = φ (y j)) :
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight *
      max 0 (logMax w.abv (fun j => X j i) - logMax w.abv (fun j => Y j i))) / H i) u
      (𝓝 (ht A x - ht A y)) :=
  multiplicity_lim_of_nonneg A hx hy (effective A hc hx hy h) hX hY

theorem count_le (hc : SmallBase M A) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : space M y ≤ space M x) :
    count A x y ≤ ht A x - ht A y :=
  count_le_of_nonneg A hx hy (effective A hc hx hy h)

end LinearSystem
end VojtaGVF

end Contact
