module

public import VojtaGVF.Embedding
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (Controlled)

namespace VojtaGVF

/-!
A test has three independently checked properties. Its absolute value is
dominated by the chosen density, its values have the stated pointwise
limit, and at finite places they are multiples of the local step.
-/
section Tests
section Max
variable {J : Type} [Fintype J] [Nonempty J]

def largest (x : J → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

lemma largest_le {x : J → ℝ} {r : ℝ} (h : ∀ j, x j ≤ r) : largest x ≤ r :=
  Finset.sup'_le _ _ (fun j _ => h j)

lemma le_largest (x : J → ℝ) (j : J) : x j ≤ largest x :=
  Finset.le_sup' _ (Finset.mem_univ j)

lemma largest_eq (x : J → ℝ) : ∃ j, largest x = x j :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty x).imp (fun _ h => h.2)

lemma largest_div (x : J → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    largest x / s = largest (fun j => x j / s) :=
  Finset.sup'_div₀ hs x _ _

lemma largest_lim {I : Type} {u : Filter I} {c : J → I → ℝ} {f : J → ℝ}
    (h : ∀ j, Tendsto (c j) u (𝓝 (f j))) :
    Tendsto (fun i => largest (fun j => c j i)) u (𝓝 (largest f)) :=
  Tendsto.finset_sup'_nhds_apply (f := c) Finset.univ_nonempty (fun j _ => h j)

end Max

namespace Joint

variable {ι E : Type} {F : ι → Type} [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
local notation "Site" => Σ i, Place (F i)

def multiple (d x : ℝ) : Prop := 0 < d → ∃ n : ℤ, x = n*d

structure Test (L : ArithmeticLimit u H F φ) (c : (Site) → ℝ) (l : L.V → ℝ) : Prop where
  ctrl : Controlled u L.ρ c
  lim (v : L.V) : Tendsto (fun z => c z / L.scl z) (L.spot v) (𝓝 (l v))
  ticks (z : Site) : multiple (step z.2) (c z)

variable {L : ArithmeticLimit u H F φ} {c d : (Σ i, Place (F i)) → ℝ} {l m : L.V → ℝ}
namespace Test

theorem integral (h : Test L c l) :
    Integrable l L.G.μ ∧
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight * c ⟨i,w⟩) / H i) u
      (𝓝 (∫ v, l v ∂L.G.μ)) :=
  L.total_limit h.ctrl h.lim

theorem log (L : ArithmeticLimit u H F φ) {x X} (hx : Ultrafield.mk X = φ x) :
    Test L (fun z => Real.log (z.2.abv (X z.1))) (fun v => Real.log (L.G.abs v x)) :=
  ⟨L.ctrl hx, fun v => L.val_lim v hx, fun _ => VojtaGVF.ticks _ _⟩

theorem zero (L : ArithmeticLimit u H F φ) : Test L (fun _ => 0) (fun _ => 0) :=
  ⟨Controlled.zero, fun v => by simp, fun _ _ => ⟨0, by simp⟩⟩

theorem add (h : Test L c l) (h' : Test L d m) :
    Test L (fun z => c z + d z) (fun v => l v + m v) := by
  refine ⟨h.ctrl.add h'.ctrl, fun v => ((h.lim v).add (h'.lim v)).congr fun z => (add_div ..).symm,
    fun z hp => ?_⟩
  obtain ⟨a,ea⟩ := h.ticks z hp
  obtain ⟨b,eb⟩ := h'.ticks z hp
  exact ⟨a+b, by rw [ea, eb, Int.cast_add, add_mul]⟩

theorem neg (h : Test L c l) : Test L (fun z => -c z) (fun v => -l v) := by
  refine ⟨h.ctrl.neg, fun v => (h.lim v).neg.congr fun z => (neg_div ..).symm, fun z hp => ?_⟩
  obtain ⟨a,ea⟩ := h.ticks z hp
  exact ⟨-a, by rw [ea, Int.cast_neg, neg_mul]⟩

theorem sub (h : Test L c l) (h' : Test L d m) :
    Test L (fun z => c z - d z) (fun v => l v - m v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul_nat (n : ℕ) (h : Test L c l) :
    Test L (fun z => n * c z) (fun v => n * l v) := by
  refine ⟨h.ctrl.const_mul _, fun v => ((h.lim v).const_mul _).congr fun z =>
    (mul_div_assoc ..).symm, fun z hp => ?_⟩
  obtain ⟨a,ea⟩ := h.ticks z hp
  exact ⟨n*a, by rw [ea, Int.cast_mul, Int.cast_natCast, mul_assoc]⟩

theorem max (h : Test L c l) (h' : Test L d m) :
    Test L (fun z => Max.max (c z) (d z)) (fun v => Max.max (l v) (m v)) := by
  refine ⟨(h.ctrl.abs.add h'.ctrl.abs).mono (.of_forall fun i w => ?_),
    fun v => ((h.lim v).max (h'.lim v)).congr fun z =>
      max_div_div_right (L.scl_pos z).le _ _, fun z => ?_⟩
  · conv_rhs => rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    rcases max_choice (c ⟨i,w⟩) (d ⟨i,w⟩) with e|e
    · rw [e]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [e]; exact le_add_of_nonneg_left (abs_nonneg _)
  · rcases max_choice (c z) (d z) with e|e
    · rw [e]; exact h.ticks _
    · rw [e]; exact h'.ticks _

theorem sup {J : Type} [Fintype J] [Nonempty J] {a : J → (Site) → ℝ} {b : J → L.V → ℝ}
    (h : ∀ j, Test L (a j) (b j)) :
    Test L (fun z => largest (fun j => a j z)) (fun v => largest (fun j => b j v)) := by
  refine ⟨Controlled.cases (fun j => (h j).ctrl) (.of_forall fun i w => ?_), fun v => ?_, fun z => ?_⟩
  · obtain ⟨j,hj⟩ := largest_eq (fun j => a j ⟨i,w⟩)
    exact .inr ⟨j, by rw [hj]⟩
  · exact (largest_lim (fun j => (h j).lim v)).congr fun z =>
      (largest_div (fun j => a j z) (L.scl_pos z).le).symm
  · obtain ⟨j,hj⟩ := largest_eq (fun j => a j z)
    rw [hj]
    exact (h j).ticks z

end Test

/-- A positive local contact costs exactly one value-group step. -/
def once {K : Type} [Field K] [NumberField K] (w : Place K) (t : ℝ) : ℝ :=
  if 0 < t then step w else 0

theorem once_eq {K : Type} [Field K] [NumberField K] (w : Place K) {t : ℝ}
    (ht : multiple (step w) t) :
    once w t = min (max 0 t) (step w) := by
  unfold once
  split
  next h =>
    rw [max_eq_right h.le]
    refine (min_eq_right ?_).symm
    rcases (step_nonneg w).eq_or_lt with he | hp
    · exact he.symm.trans_le h.le
    obtain ⟨n,hn⟩ := ht hp
    rw [hn] at h ⊢
    have : (0 : ℝ) < n := pos_of_mul_pos_left h hp.le
    have hn : 1 ≤ n := Int.add_one_le_of_lt (by exact_mod_cast this)
    exact le_mul_of_one_le_left hp.le (by exact_mod_cast hn)
  next h => rw [max_eq_left (le_of_not_gt h), min_eq_left (step_nonneg _)]

/-- A change on a negligible set of stages preserves a test provided
the new values are still in the value group at every place. -/
theorem Test.replace (h : Test L c l) (he : ∀ᶠ i in u, ∀ w, c ⟨i,w⟩ = d ⟨i,w⟩)
    (hd : ∀ z, multiple (step z.2) (d z)) : Test L d l := by
  refine ⟨h.ctrl.mono ?_,fun v => (h.lim v).congr' ?_,hd⟩
  · filter_upwards [he] with i hi w
    exact le_of_eq (congrArg abs (hi w).symm)
  filter_upwards [(L.proj v).eventually he] with z hz
  rw [show c z = d z from hz z.2]

lemma Test.truncated (h : Test L c l) :
    Test L (fun z => once z.2 (c z)) (fun v => cutoff (l v) (gap L v)) := by
  refine ⟨h.ctrl.mono (.of_forall fun i w => ?_), fun v => ?_, fun z _ => ?_⟩
  · rw [once_eq _ (h.ticks _), abs_of_nonneg (le_min (le_max_left ..) (step_nonneg _))]
    exact (min_le_left _ _).trans (max_le (abs_nonneg _) (le_abs_self _))
  · refine (tendsto_cutoff (h.lim v) (gap_limit L v)).congr fun z => ?_
    have hs := L.scl_pos z
    rw [once_eq _ (h.ticks z), ← min_div_div_right hs.le, ← max_div_div_right hs.le,
      zero_div, cutoff, show ENNReal.ofReal (c z / L.scl z) = ENNReal.ofReal (Max.max 0 (c z / L.scl z)) by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (c z / L.scl z) from bot_le)],
      ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (le_min (le_max_left ..)
        (div_nonneg (step_nonneg _) hs.le))]
  · unfold once
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

/-- The general truncation principle. Neither convergence of unbounded
multiplicities nor a common bound on the unscaled places is postulated. -/
theorem countIntegral (h : Test L c l) :
    Integrable (fun v => cutoff (l v) (gap L v)) L.G.μ ∧
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight * once w (c ⟨i,w⟩)) / H i) u
      (𝓝 (∫ v, cutoff (l v) (gap L v) ∂L.G.μ)) :=
  h.truncated.integral

end Joint

end Tests

/-! Heights on the same space that measures reduction. -/
section JointHeight
variable {J : Type} [Fintype J]

/-- The logarithm is taken *after* the supremum, so that zero coordinates
do not artificially raise a negative local height to zero. -/
def logMax {K : Type} [Field K] (a : AbsoluteValue K ℝ) (x : J → K) : ℝ :=
  Real.log (⨆ i, a (x i))

lemma logMax_eq {K : Type} [Field K] (a : AbsoluteValue K ℝ) (x : J → K)
    (p : J → Prop) [Fintype {i // p i}] [Nonempty {i // p i}]
    (hp : ∀ i, p i ↔ x i ≠ 0) :
    logMax a x = largest (fun i : {i // p i} => Real.log (a (x i))) := by
  obtain ⟨i,hi⟩ := largest_eq (fun i : {i // p i} => Real.log (a (x i)))
  have : Nonempty J := ⟨i.val⟩
  rw [hi, logMax]
  congr 1
  refine le_antisymm (ciSup_le fun j => ?_) (le_ciSup (Set.finite_range (fun k => a (x k))).bddAbove i.val)
  by_cases hj : x j = 0
  · rw [hj,map_zero]; exact a.nonneg _
  apply (Real.log_le_log_iff (a.pos hj) (a.pos ((hp _).mp i.prop))).mp
  exact (le_largest (fun i : {i // p i} => Real.log (a (x i)))
    ⟨j, (hp _).mpr hj⟩).trans_eq hi

namespace Joint

variable {ι E : Type} {F : ι → Type} [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
local notation "Site" => Σ i, Place (F i)

variable (L : ArithmeticLimit u H F φ)

theorem logMaxTest {x : J → E} (hx : x ≠ 0) {X : J → ∀ i, F i}
    (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) :
    Test L (fun z => logMax z.2.abv (fun j => X j z.1)) (fun v => logMax (L.G.abs v) x) := by
  classical
  let p := fun j => x j ≠ 0
  obtain ⟨j₀,h₀⟩ := Function.ne_iff.mp hx
  have : Nonempty {j // p j} := ⟨⟨j₀,h₀⟩⟩
  have : Nonempty J := ⟨j₀⟩
  have hg : ∀ᶠ i in u, ∀ j, p j ↔ X j i ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : x j = 0
    · have hz := Ultrafield.mk_eq_zero.mp ((hX j).trans (by rw [hj,map_zero]))
      filter_upwards [hz] with i hi
      simp [p,hj,hi]
    · have hn := Ultrafield.mk_ne_zero.mp ((hX j).symm ▸ (map_ne_zero φ).mpr hj)
      filter_upwards [hn] with i hi
      simp [p,hj,hi]
  have ht := Test.sup fun j : {j // p j} => Test.log L (hX j)
  refine ⟨ht.ctrl.mono ?_, fun v => ?_, fun z => ?_⟩
  · filter_upwards [hg] with i hi w
    rw [logMax_eq _ _ p hi]
  · rw [logMax_eq _ x p (fun _ => Iff.rfl)]
    refine (ht.lim v).congr' ?_
    filter_upwards [(L.proj v).eventually hg] with z hz
    rw [logMax_eq _ _ p hz]
  · obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j => z.2.abv (X j z.1))
    rw [logMax, ← hj]
    exact ticks _ _

/-- Proposition 2.2, projective height and product formula with one measure. -/
theorem heightIntegral {x : J → E} (hx : x ≠ 0) {X : J → ∀ i, F i}
    (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) :
    Integrable (fun v => logMax (L.G.abs v) x) L.G.μ ∧
    Tendsto (fun i => projectiveHeight (fun j => X j i) / H i) u
      (𝓝 (∫ v, logMax (L.G.abs v) x ∂L.G.μ)) ∧
    (∀ y : E, (∫ v, Real.log (L.G.abs v y) ∂L.G.μ) = 0) := by
  obtain ⟨hint, lim⟩ := (logMaxTest L hx hX).integral
  refine ⟨hint, lim.congr fun i => ?_, L.G.prod_eq⟩
  rw [projectiveHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _)]
  rfl

/-- The affine, one-element height. -/
def positiveLog (x : E) (v : L.V) : ℝ := max 0 (Real.log (L.G.abs v x))

theorem numberHeight {x X} (hx : Ultrafield.mk X = φ x) :
    Integrable (positiveLog L x) L.G.μ ∧
    Tendsto (fun i => height (X i) / H i) u
      (𝓝 (∫ v, positiveLog L x v ∂L.G.μ)) := by
  obtain ⟨hi, ht⟩ := ((Test.zero L).max (Test.log L hx)).integral
  refine ⟨hi, ht.congr fun i => ?_⟩
  rw [height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _)]
  congr 1
  refine finsum_congr fun w => congrArg (w.weight * ·) ?_
  let f (o : Option Unit) := w.abv (o.elim 1 (fun _ => X i))
  have eq : (⨆ o, f o) = max 1 (w.abv (X i)) := by
    refine le_antisymm (ciSup_le ?_) (max_le ?_ ?_)
    · rintro (_|_) <;> simp [f]
    · simpa [f] using le_ciSup (Set.finite_range f).bddAbove none
    · exact le_ciSup (Set.finite_range f).bddAbove (some ())
  rw [eq]
  rcases le_total 1 (w.abv (X i)) with h|h
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos (w.abv.nonneg _) h)]

/-- Height zero implies unit absolute value a.e. for each nonzero element. -/
theorem smallUnit {x X} (hx : Ultrafield.mk X = φ x) (hn : x ≠ 0)
    (h : Tendsto (fun i => height (X i) / H i) u (𝓝 0)) :
    ∀ᵐ v ∂L.G.μ, L.G.abs v x = 1 := by
  obtain ⟨hi,ht⟩ := L.total_limit (L.ctrl hx).abs (g := fun v => |Real.log (L.G.abs v x)|)
    (fun v => (L.val_lim v hx).abs.congr fun z => by rw [abs_div, abs_of_pos (L.scl_pos z)])
  have he : (∫ v, |Real.log (L.G.abs v x)| ∂L.G.μ) = 0 := by
    have ht' := h.const_mul 2
    rw [mul_zero] at ht'
    refine tendsto_nhds_unique ht (ht'.congr fun i => ?_)
    simp only [ArithmeticLimit.abs_log_sum, mul_div_assoc]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp he] with v hv
  have hv' : Real.log (L.G.abs v x) = 0 := abs_eq_zero.mp hv
  rw [← Real.exp_log ((L.G.abs v).pos hn), hv', Real.exp_zero]

end Joint

end JointHeight

/-! §2.5. Primitive reduction of a system of homogeneous equations. -/
section Projective
namespace Projective

variable {A J : Type} [Fintype A] [Fintype J] [Nonempty J]
  {B : J → Type} [∀ j, Fintype (B j)] {K : Type} [Field K]

def normMax {D : Type} (v : AbsoluteValue K ℝ) (x : D → K) := ⨆ i, v (x i)

lemma pos {D : Type} [Finite D] (v : AbsoluteValue K ℝ) {x : D → K} (hx : x ≠ 0) :
    0 < normMax v x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (v.pos hi).trans_le (le_ciSup (Set.finite_range (fun j => v (x j))).bddAbove i)

/-- The forms are indexed by their monomials. They may have different degrees. -/
def evaluate (q : ∀ j, B j → A → ℕ) (x : A → K) (a : ∀ j, B j → K) (j : J) : K :=
  ∑ b, a j b * ∏ i, x i ^ q j b i

def lambda (v : AbsoluteValue K ℝ) (d : J → ℕ) (x : A → K) (a : ∀ j, B j → K)
    (y : J → K) : ℝ :=
  -largest (fun j => -(logMax v (a j) + d j * logMax v x - Real.log (v (y j))))

/-- Exactly the strict inequality after dividing the point and each form by
a coordinate of maximal absolute value. -/
def reduces (v : AbsoluteValue K ℝ) (d : J → ℕ) (x : A → K) (a : ∀ j, B j → K)
    (y : J → K) : Prop :=
  ∀ j, v (y j) < normMax v (a j) * normMax v x ^ d j

theorem reduces_iff (v : AbsoluteValue K ℝ) (d : J → ℕ) {x : A → K} {a : ∀ j, B j → K}
    {y : J → K} (hx : x ≠ 0) (ha : ∀ j, a j ≠ 0) (hy : ∀ j, y j ≠ 0) :
    reduces v d x a y ↔ 0 < lambda v d x a y := by
  let l j := logMax v (a j) + d j * logMax v x - Real.log (v (y j))
  have he (j : J) :
      v (y j) < normMax v (a j) * normMax v x ^ d j ↔ 0 < l j := by
    unfold l
    rw [← Real.log_lt_log_iff (v.pos (hy j)) (mul_pos (pos v (ha j)) (pow_pos (pos v hx) _)),
      Real.log_mul (pos v (ha j)).ne' (pow_pos (pos v hx) _).ne', Real.log_pow, sub_pos]
    rfl
  constructor
  · intro h
    obtain ⟨j,hj⟩ := largest_eq (fun j => -l j)
    change 0 < -largest (fun j => -l j)
    rw [hj,neg_neg]
    exact (he j).mp (h j)
  · intro h j
    apply (he j).mpr
    exact neg_neg (l j) ▸ lt_of_lt_of_le h (neg_le_neg (le_largest (fun j => -l j) j))

theorem lambda_nonneg (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (d : J → ℕ) (q : ∀ j, B j → A → ℕ) (hq : ∀ j b, ∑ i, q j b i = d j)
    {x : A → K} {a : ∀ j, B j → K} (hx : x ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hy : ∀ j, evaluate q x a j ≠ 0) :
    0 ≤ lambda v d x a (evaluate q x a) := by
  refine neg_nonneg.mpr (largest_le fun j => neg_nonpos.mpr (sub_nonneg.mpr ?_))
  have hmax : v (evaluate q x a j) ≤ normMax v (a j) * normMax v x ^ d j := by
    obtain ⟨b,hb⟩ := Function.ne_iff.mp (ha j)
    have : Nonempty (B j) := ⟨b⟩
    unfold evaluate
    refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun k _ => ?_)
    rw [map_mul, map_prod, ← hq j k, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul (le_ciSup (Set.finite_range (fun b => v (a j b))).bddAbove k)
      (Finset.prod_le_prod₀ ?_ ?_) (Finset.prod_nonneg fun _ _ => v.nonneg _) (pos v (ha j)).le
    · exact fun _ _ => v.nonneg _
    · intro i _
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg _)
        (le_ciSup (Set.finite_range (fun k => v (x k))).bddAbove i) _
  have h := Real.log_le_log (v.pos (hy j)) hmax
  rw [Real.log_mul (pos v (ha j)).ne' (pow_pos (pos v hx) _).ne', Real.log_pow] at h
  exact h

open Joint
open scoped Classical in
def localCount {M : Type} [Field M] [NumberField M] (w : Place M)
    (d : J → ℕ) (q : ∀ j, B j → A → ℕ) (x : A → M) (a : ∀ j, B j → M) :=
  if reduces w.abv d x a (evaluate q x a) then step w else 0

variable {ι E : Type} {F : ι → Type} [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
  (L : ArithmeticLimit u H F φ)

omit [∀ i, NumberField (F i)] in
lemma nonzero_specializes {M : Type} {x : M → E} {X : M → ∀ i, F i}
    (hx : x ≠ 0) (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) :
    ∀ᶠ i in u, (fun j => X j i) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have ht := Ultrafield.mk_ne_zero.mp ((hX j).symm ▸ (map_ne_zero φ).mpr hj)
  exact ht.mono fun _ h he => h (congrFun he j)

theorem cutoff_test
    (d : J → ℕ) (q : ∀ j, B j → A → ℕ) (hq : ∀ j b, ∑ i, q j b i = d j)
    {x : A → E} {a : ∀ j, B j → E} (hx : x ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hy : ∀ j, evaluate q x a j ≠ 0)
    {X : A → ∀ i, F i} {C : ∀ j, B j → ∀ i, F i}
    (hX : ∀ t, Ultrafield.mk (X t) = φ (x t))
    (hC : ∀ j t, Ultrafield.mk (C j t) = φ (a j t)) :
    let lam v := lambda (L.G.abs v) d x a (evaluate q x a)
    (∀ v, 0 ≤ lam v) ∧
    Test L (fun z => localCount z.2 d q (fun t => X t z.1) (fun j t => C j t z.1))
      (fun v => cutoff (lam v) (gap L v)) := by
  classical
  let Y (j : J) (i : ι) := evaluate q (fun t => X t i) (fun k t => C k t i) j
  have hY (j) : Ultrafield.mk (Y j) = φ (evaluate q x a j) := by
    have he : Y j = ∑ b, C j b * ∏ t, X t ^ q j b t := by
      ext i
      simp only [Y, evaluate, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
    rw [he, evaluate]
    simp only [map_sum, map_mul, map_prod, map_pow, hX, hC]
  have ty := Test.sup fun j =>
    (((logMaxTest L (ha j) (hC j)).add ((logMaxTest L hx hX).mul_nat (d j))).sub
      (Test.log L (hY j))).neg
  refine ⟨fun v => lambda_nonneg _ (L.G.nonarch v) d q hq hx ha hy,
    ty.neg.truncated.replace ?_ ?ticks⟩
  case ticks =>
    intro z _
    unfold localCount
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have hn : ∀ᶠ i in u, ∀ j, Y j i ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ((hY j).symm ▸ (map_ne_zero φ).mpr (hy j))
  filter_upwards [hn, nonzero_specializes hx hX,
    eventually_all.mpr fun j => nonzero_specializes (ha j) (hC j)] with i hi hxi hci w
  rw [localCount, once]
  exact if_congr (reduces_iff w.abv d hxi hci hi).symm rfl rfl

/-- Proposition 2.5. Remove equations with identically zero value before
forming this list. For ordinary homogeneous polynomials use their supports
as the finite types B j and their exponent vectors as q j. -/
theorem cutoff_formula
    (d : J → ℕ) (q : ∀ j, B j → A → ℕ) (hq : ∀ j b, ∑ i, q j b i = d j)
    {x : A → E} {a : ∀ j, B j → E} (hx : x ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hy : ∀ j, evaluate q x a j ≠ 0)
    {X : A → ∀ i, F i} {C : ∀ j, B j → ∀ i, F i}
    (hX : ∀ t, Ultrafield.mk (X t) = φ (x t))
    (hC : ∀ j t, Ultrafield.mk (C j t) = φ (a j t)) :
    let lam v := lambda (L.G.abs v) d x a (evaluate q x a)
    (∀ v, 0 ≤ lam v) ∧ Integrable (fun v => cutoff (lam v) (gap L v)) L.G.μ ∧
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight *
      localCount w d q (fun t => X t i) (fun j t => C j t i)) / H i) u
      (𝓝 (∫ v, cutoff (lam v) (gap L v) ∂L.G.μ)) := by
  obtain ⟨h,ht⟩ := cutoff_test L d q hq hx ha hy hX hC
  exact ⟨h,ht.integral⟩

set_option maxHeartbeats 600000 in
/-- A positive contribution to truncated counting is supported on genuinely
discrete, nontrivial fibres. This concerns the full completed residue field,
even when the embedded field does not contain a uniformizer. -/
theorem discrete_of_contributes (v : L.V)
    (d : J → ℕ) {x : A → E} {a : ∀ j, B j → E} {y : J → E}
    (hx : x ≠ 0) (ha : ∀ j, a j ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hp : 0 < cutoff (lambda (L.G.abs v) d x a y) (gap L v)) :
    0 < (gap L v).toReal ∧
    logs (fibre L v) = Set.range (fun n : ℤ => (n : ℝ) * (gap L v).toReal) := by
  unfold gap at *
  have hz : gamma (fibre L v) ≠ 0 := by
    intro h
    simp [cutoff,h] at hp
  have ht : gamma (fibre L v) ≠ ∞ := by
    intro h
    obtain ⟨e, he⟩ := embedding L v
    have hv (r : E) (hr : r ≠ 0) : L.G.abs v r = 1 :=
      (he r).symm.trans ((gamma_top_iff (fibre L v)).mp h (e r) ((map_ne_zero e).mpr hr))
    have hm {D : Type} [Fintype D] {z : D → E} (hu : z ≠ 0) :
        logMax (L.G.abs v) z = 0 := by
      classical
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
      have : Nonempty {i // z i ≠ 0} := ⟨i, hi⟩
      rw [logMax_eq _ _ (fun i => z i ≠ 0) (fun i => Iff.rfl)]
      obtain ⟨j,hj⟩ := largest_eq (fun i : {i // z i ≠ 0} => Real.log (L.G.abs v (z i)))
      exact hj.trans (by rw [hv _ j.property, Real.log_one])
    obtain ⟨j,hj⟩ := largest_eq (fun j => -(logMax (L.G.abs v) (a j) +
      d j * logMax (L.G.abs v) x - Real.log (L.G.abs v (y j))))
    rw [lambda, hj, hm hx, hm (ha j), hv _ (hy j)] at hp
    simp [cutoff] at hp
  exact ⟨ENNReal.toReal_pos hz ht, (Places.placeMesh (F := fun z : Σ i, Place (F i) => F z.1)
    (fun z => z.2)
    L.scl_pos (L.spot v) (shrink L v)).discrete hz ht⟩

end Projective

end Projective

end VojtaGVF
