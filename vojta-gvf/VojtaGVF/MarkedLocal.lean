module

public import VojtaGVF.JointHeight
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry

section MarkedDet
open Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Fields
namespace VojtaGVF.Marked

/-!
Each mark is the zero of a binary linear form aX+bY. The anchor can be
any mark, including infinity. The block of the absolute differential
matrix coming from the moving coefficients is retained.
-/

variable {M E I T : Type} [Field M] [Field E] [Algebra M E]

def form (p : M × M) (x : E) : E :=
  algebraMap M E p.1 * x + algebraMap M E p.2

def delta (p q : M × M) := p.1 * q.2 - q.1 * p.2

def ratio (p q : M × M) (x : E) := form p x / form q x

def derivative (p q : M × M) (x : E) :=
  algebraMap M E (delta p q) / (form p x * form q x)

def charts (x : I → E) (t : T → M) (p q : I → M × M) : I ⊕ T → E :=
  Sum.elim (fun i => ratio (p i) (q i) (x i)) (algebraMap M E ∘ t)

variable [CharZero M] [CharZero E] {x : I → E} {t : T → M}
  (ht : IsTranscendenceBasis ℚ t) (hx : IsTranscendenceBasis M x)

abbrev mixedBasis := kaehlerBasis (ht.sumElim_comp hx)

private lemma coord_map (i : I) :
    (mixedBasis ht hx).coord (.inl i) =
      ((kaehlerBasis hx).coord i).comp (KaehlerDifferential.map ℚ M E E) := by
  classical
  apply (mixedBasis ht hx).ext
  rintro (j|j)
  · rw [LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self, mixedBasis,
      kaehlerBasis_apply, map_D]
    simp only [Sum.elim_inl, Algebra.algebraMap_self_apply, ← kaehlerBasis_apply hx,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Sum.inl.injEq]
  · rw [LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self, mixedBasis,
      kaehlerBasis_apply, map_D]
    simp

omit [CharZero M] [CharZero E] in
private lemma ratio_D {p q : M × M} {y : E} (hp : form p y ≠ 0) (hq : form q y ≠ 0) :
    dlog M (ratio p q y) = derivative p q y • D M E y := by
  rw [ratio, dlog_div M hp hq]
  have he (a : M × M) : dlog M (form a y) =
      ((form a y)⁻¹ * algebraMap M E a.1) • D M E y := by
    rw [dlog]
    have hd : D M E (form a y) = algebraMap M E a.1 • D M E y := by
      rw [form, map_add, Derivation.leibniz, Derivation.map_algebraMap,
        Derivation.map_algebraMap, smul_zero, add_zero, add_zero]
    rw [hd, smul_smul]
  rw [he, he, ← sub_smul]
  congr 1
  unfold derivative delta
  rw [map_sub, map_mul, map_mul]
  field_simp
  unfold form
  ring

variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- Jacobian with respect to dx, with the coefficient field held fixed. -/
def relative (f : I → E) := (kaehlerBasis hx).det (fun i => dlog M (f i))

/-- The added coefficient columns form a diagonal block. The other block
of derivatives of the coefficients is unrestricted. -/
theorem mixed_det (f : I → E) :
    (mixedBasis ht hx).det
      (fun j => dlog ℚ (Sum.elim f (algebraMap M E ∘ t) j)) =
    relative hx f * ∏ j, (algebraMap M E (t j))⁻¹ := by
  let b := mixedBasis ht hx
  let A := b.toMatrix (fun j => dlog ℚ (Sum.elim f (algebraMap M E ∘ t) j))
  let C := (kaehlerBasis hx).toMatrix (fun i => dlog M (f i))
  let R j := (algebraMap M E (t j))⁻¹
  have left (i j : I) : A (.inl i) (.inl j) = C i j := by
    change (mixedBasis ht hx).repr (dlog ℚ (f j)) (.inl i) =
      (kaehlerBasis hx).repr (dlog M (f j)) i
    rw [← Basis.coord_apply, coord_map, LinearMap.comp_apply, dlog, map_smul, map_D,
      Algebra.algebraMap_self_apply]
    rfl
  have right (i : I ⊕ T) (j : T) : A i (.inr j) = R j * (if Sum.inr j = i then 1 else 0) := by
    change b.repr (dlog ℚ (algebraMap M E (t j))) i = _
    have h : D ℚ E (algebraMap M E (t j)) = b (.inr j) :=
      (kaehlerBasis_apply (ht.sumElim_comp hx) (.inr j)).symm
    rw [dlog, h, map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  have he : A = Matrix.fromBlocks C 0 A.toBlocks₂₁ (Matrix.diagonal R) := by
    ext (i|i) (j|j)
    · exact left _ _
    · simp [right]
    · rfl
    · by_cases e : i = j
      · subst j; simp [right]
      · simp [right, e, Ne.symm e]
  change A.det = C.det * _
  rw [he, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]

omit [CharZero M] in
theorem relative_self : relative hx x = ∏ i, (x i)⁻¹ := by
  unfold relative
  simp_rw [dlog, ← kaehlerBasis_apply hx]
  rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul,mul_one]

/-- Specialization to ratios of marked linear forms. -/
theorem determinant (p q : I → M × M) (hp : ∀ i, form (p i) (x i) ≠ 0)
    (hq : ∀ i, form (q i) (x i) ≠ 0) :
    (mixedBasis ht hx).det (fun j => dlog ℚ (charts x t p q j)) =
    (∏ i, derivative (p i) (q i) (x i)) * ∏ j, (algebraMap M E (t j))⁻¹ := by
  unfold charts
  rw [mixed_det]
  congr 1
  have h (i : I) : dlog M (ratio (p i) (q i) (x i)) =
      derivative (p i) (q i) (x i) • kaehlerBasis hx i := by
    rw [kaehlerBasis_apply, ratio_D (hp i) (hq i)]
  unfold relative
  simp_rw [h]
  rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul,mul_one]

end VojtaGVF.Marked

end MarkedDet

/-! Simultaneous charts. A single penalty suffices for the union. -/
section Charts
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (Controlled)
namespace VojtaGVF
namespace Joint

variable {ι E : Type} {F : ι → Type} [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
local notation "Site" => Σ i, Place (F i)

variable (L : ArithmeticLimit u H F φ)
  {A I : Type} [Fintype A] [Nonempty A] [Fintype I]

theorem penaltyTest (x : I → E) (hx : ∀ j, x j ≠ 0)
    {X : I → ∀ i, F i} (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) :
    Test L (fun z => penalty z.2 (fun j => X j z.1))
      (fun v => cutoff (amplitude fun j => Real.log (L.G.abs v (x j))) (gap L v)) := by
  have he : ∀ᶠ i in u, ∀ j, X j i ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ((hX j).symm ▸ (map_ne_zero φ).mpr (hx j))
  refine ⟨?_,fun v => ?_,fun z _ => ?_⟩
  · refine (Controlled.sum (fun j => (L.ctrl (hX j)).abs)).mono ?_
    filter_upwards [he] with i hi w
    rw [abs_of_nonneg (penalty_nonneg _ _), penalty_eq_min _ _ hi]
    exact (min_le_left ..).trans ((amplitude_le_sum _).trans (le_abs_self _))
  · exact penalty_of_limit (F := fun z : Site => F z.1) (u := L.spot v)
      (w := fun z => z.2) (l := fun j => Real.log (L.G.abs v (x j))) L.scl_pos (gap_limit L v)
      (x := fun z j => X j z.1) ((L.proj v).eventually he) (fun j => L.val_lim v (hX j))
  · unfold penalty
    split
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩

/-- Joint contact at zero or infinity, over arbitrary varying number fields. -/
theorem jointPenalty (x : I → E) (hx : ∀ j, x j ≠ 0)
    {X : I → ∀ i, F i} (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) :
    let f v := cutoff (amplitude fun j => Real.log (L.G.abs v (x j))) (gap L v)
    Integrable f L.G.μ ∧
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight * penalty w (fun j => X j i)) / H i) u
      (𝓝 (∫ v, f v ∂L.G.μ)) :=
  (penaltyTest L x hx hX).integral

omit [∀ i, NumberField (F i)] in
/-- A field homomorphism to an ultrafield provides all the specialization
laws used by the arithmetic criterion. -/
theorem isEval (φ : E →+* Ultrafield u F) :
    IsEval u (fun x => (φ x).rep) where
  zero := Ultrafield.mk_eq_zero.mp ((Ultrafield.mk_rep _).trans (map_zero φ))
  one := (Ultrafield.mk_eq_mk (x := (φ 1).rep) (y := 1)).mp (by rw [Ultrafield.mk_rep,map_one,map_one])
  add x y := (Ultrafield.mk_eq_mk (x := (φ (x+y)).rep) (y := (φ x).rep + (φ y).rep)).mp
    (by simp only [Ultrafield.mk_rep, map_add])
  mul x y := (Ultrafield.mk_eq_mk (x := (φ (x*y)).rep) (y := (φ x).rep * (φ y).rep)).mp
    (by simp only [Ultrafield.mk_rep, map_mul])

open Module

/-- A chart pays for just the nonunits of that chart. -/
def net (f : A → I → E) (J : A → E) (v : L.V) (a : A) :=
  Real.log (L.G.abs v (J a)) -
    cutoff (amplitude fun i => Real.log (L.G.abs v (f a i))) (gap L v)

/-- The maximum is taken after subtracting the local penalty. This permits
a different chart at each place and gives coefficient one on the discriminant. -/
theorem bestIntegral [CharZero E] [Algebra.EssFiniteType ℚ E]
    (jac : BoundedDegreeJacobianBound) {ev : E → ∀ i, F i} (he : IsEval u ev)
    (he' : ∀ a, Ultrafield.mk (ev a) = φ a) (hd : ∃ r, ∀ i, finrank ℚ (F i) ≤ r)
    (hh : Tendsto H u atTop) (hb : ∀ a, ∃ C, ∀ᶠ i in u, height (ev a i) ≤ C * H i)
    [DecidableEq I] (b : Basis I E Ω[E⁄ℚ]) (f : A → I → E) (hf : ∀ a i, f a i ≠ 0)
    (J : A → E) (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i))) (hn : ∀ a, J a ≠ 0)
    {D : ℝ} (hD : Tendsto (fun i => Real.log |NumberField.discr (F i)| /
      finrank ℚ (F i) / H i) u (𝓝 D)) :
    Integrable (fun v => largest (net L f J v)) L.G.μ ∧
    (∫ v, largest (net L f J v) ∂L.G.μ) ≤ D := by
  have tests := Test.sup fun a => (Test.log L (he' (J a))).sub
    (penaltyTest L (f a) (hf a) fun j => he' (f a j))
  obtain ⟨hi,ht⟩ := tests.integral
  refine ⟨hi,le_of_forall_pos_le_add fun ε hp => ?_⟩
  apply le_of_tendsto_of_tendsto ht (hD.add_const ε)
  filter_upwards [jac he hd hh hb b f hf J hJ hn hp,hh.eventually (eventually_gt_atTop 0)]
    with i hw hpos
  choose sel hsel using fun w : Place (F i) =>
    largest_eq (fun a => Real.log (w.abv (ev (J a) i)) - penalty w (fun j => ev (f a j) i))
  simp_rw [hsel]
  rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
  exact hw sel

end Joint

open Module
namespace Joint

variable {ι E : Type} [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u (fun _ => ℚ)}
  (L : ArithmeticLimit u H (fun _ => ℚ) φ)

def jointLog {A I : Type} [Fintype A] [Fintype I] (f : A → I → E) (v : L.V) :=
  amplitude (fun p : A × I => Real.log (L.G.abs v (f p.1 p.2)))

end Joint
end VojtaGVF

end Charts

section MarkedLocal
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Marked

variable {M E I T : Type} {J : I → Type} [Field M] [Field E] [Algebra M E]

/-- The distinguished mark is indexed by none. The other indices number
the possible choices of a numerator in one row. -/
abbrev Marks (M : Type) {I : Type} (J : I → Type) := ∀ i, Option (J i) → M × M

def Separated (m : Marks M J) := ∀ i j k, j ≠ k → delta (m i j) (m i k) ≠ 0

def Regular (m : Marks M J) (x : I → E) := ∀ i j, form (m i j) (x i) ≠ 0

def coeff (p : M × M) : Bool → M := fun b => if b then p.1 else p.2

lemma Separated.nonzero [∀ i, Nonempty (J i)] {m : Marks M J} (hm : Separated m)
    (i : I) (j : Option (J i)) : coeff (m i j) ≠ 0 := by
  intro h
  have ha : (m i j).1 = 0 := congrFun h true
  have hb : (m i j).2 = 0 := congrFun h false
  obtain ⟨k,hk⟩ : ∃ k, j ≠ k := exists_ne j |>.imp fun _ h => h.symm
  exact hm i j k hk (by simp [delta,ha,hb])

lemma Separated.regular [∀ i, Nonempty (J i)] {m : Marks M J} (hm : Separated m)
    {x : I → E} (hx : AlgebraicIndependent M x) : Regular m x := by
  intro i j he
  unfold form at he
  by_cases ha : (m i j).1 = 0
  · have hb : (m i j).2 = 0 := by simpa [ha] using he
    exact hm.nonzero i j (by ext b; cases b <;> simp [coeff,ha,hb])
  have hy : x i = algebraMap M E (-(m i j).2 / (m i j).1) := by
    rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero _).mpr ha), mul_comm]
    exact eq_neg_of_add_eq_zero_left he
  exact hx.transcendental i (hy.symm ▸ isAlgebraic_algebraMap (x := -(m i j).2 / (m i j).1))

def Trivial (w : AbsoluteValue E ℝ) (M : Type) [Field M] [Algebra M E] :=
  ∀ a : M, a ≠ 0 → w (algebraMap M E a) = 1

variable {w : AbsoluteValue E ℝ}

private lemma trivial_le (hw : Trivial w M) (a : M) : w (algebraMap M E a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (hw a ha).le

private lemma upper (hu : IsNonarchimedean w) (hw : Trivial w M) (x : E) (p : M × M) :
    w (form p x) ≤ max 1 (w x) := by
  refine (hu _ _).trans (max_le ?_ ((trivial_le hw _).trans (le_max_left ..)))
  rw [map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) (trivial_le hw _)).trans (le_max_right ..)

/-- Distinct zeros of binary forms stay distinct over an absolute value
which is trivial on the coefficients. -/
lemma max_pair (hu : IsNonarchimedean w) (hw : Trivial w M)
    {p q : M × M} (h : delta p q ≠ 0) (x : E) :
    max (w (form p x)) (w (form q x)) = max 1 (w x) := by
  have hsub (a b : E) : w (a - b) ≤ max (w a) (w b) := by
    simpa only [sub_eq_add_neg, w.map_neg] using hu a (-b)
  have ub (a b : M) :
      w (form p x * algebraMap M E a - form q x * algebraMap M E b) ≤
        max (w (form p x)) (w (form q x)) := by
    refine (hsub _ _).trans (max_le_max ?_ ?_) <;>
      rw [map_mul] <;> exact mul_le_of_le_one_right (w.nonneg _) (trivial_le hw _)
  refine le_antisymm (max_le (upper hu hw _ _) (upper hu hw _ _)) (max_le ?_ ?_)
  · have he : form p x * algebraMap M E q.1 - form q x * algebraMap M E p.1 =
        -(algebraMap M E (delta p q)) := by
      simp only [form,delta,map_sub,map_mul]; ring
    simpa only [he, w.map_neg, hw _ h] using ub q.1 p.1
  · have he : form p x * algebraMap M E q.2 - form q x * algebraMap M E p.2 =
        algebraMap M E (delta p q) * x := by
      simp only [form,delta,map_sub,map_mul]; ring
    simpa only [he, map_mul w _ x, hw _ h, one_mul] using ub q.2 p.2

def size (w : AbsoluteValue E ℝ) (x : E) := max 0 (Real.log (w x))

lemma log_size {x : E} (hx : x ≠ 0) : Real.log (max 1 (w x)) = size w x := by
  unfold size
  rcases le_total 1 (w x) with h|h
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos (w.pos hx).le h)]

lemma log_upper (hu : IsNonarchimedean w) (hw : Trivial w M) {x : E} (hx : x ≠ 0)
    {p : M × M} (hp : form p x ≠ 0) :
    Real.log (w (form p x)) ≤ size w x :=
  (Real.log_le_log (w.pos hp) (upper hu hw x p)).trans_eq (log_size hx)

def row (w : AbsoluteValue E ℝ) {B : Type} [Fintype B] (m : Option B → M × M) (x : E) :=
  ((Fintype.card B : ℝ) - 1) * size w x - ∑ j, Real.log (w (form (m j) x))

/-- At most one mark is closer than the generic value. Selecting the
closest non-anchor gives the log-canonical degree plus product-formula terms. -/
theorem best_row {B : Type} [Fintype B] [Nonempty B]
    (hu : IsNonarchimedean w) (hw : Trivial w M)
    {m : Option B → M × M} (hm : ∀ j k, j ≠ k → delta (m j) (m k) ≠ 0)
    {x : E} (hx : x ≠ 0) (hr : ∀ j, form (m j) x ≠ 0) :
    ∃ j : B, row w m x = Real.log (w (derivative (m (some j)) (m none) x)) := by
  classical
  let f (j : B) := w (form (m (some j)) x)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have he : ∑ k, (size w x - Real.log (f k)) = size w x - Real.log (f j) := by
    refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_
    intro k hk hne
    have hh : max (f j) (f k) = max 1 (w x) :=
      max_pair hu hw (hm _ _ (by simpa using Ne.symm hne)) x
    rw [max_eq_right (hj k hk)] at hh
    rw [hh, log_size hx, sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  refine ⟨j, ?_⟩
  rw [row, Fintype.sum_option, derivative, map_div₀,
    hw _ (hm _ _ (by simp)), map_mul, one_div, Real.log_inv,
    Real.log_mul (w.pos (hr _)).ne' (w.pos (hr _)).ne']
  dsimp only [f] at he
  linarith

/-- The projective contact is unchanged by rescaling the binary form.
At a finite place it is positive precisely for coincident reductions. -/
def contact (w : AbsoluteValue E ℝ) (p : M × M) (x : E) :=
  logMax w ((algebraMap M E) ∘ coeff p) + size w x - Real.log (w (form p x))

theorem contact_eq (hw : Trivial w M) (p : M × M) (x : E) :
    contact w p x = size w x - Real.log (w (form p x)) := by
  have he : logMax w ((algebraMap M E) ∘ coeff p) = 0 := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun j => w (algebraMap M E (coeff p j)))
    unfold logMax
    simp only [Function.comp_apply, ← hi]
    by_cases h : coeff p i = 0
    · simp [h]
    · rw [hw _ h, Real.log_one]
  rw [contact, he, zero_add]

variable [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [Fintype I] [Nonempty I]
   {x : I → E} {m : Marks M J} {t : T → M}

scoped instance flags (J : I → Type) : Nonempty (Σ i, Option (J i)) :=
  ⟨⟨Classical.arbitrary _, none⟩⟩

def unionLog (w : AbsoluteValue E ℝ) (m : Marks M J) (x : I → E) :=
  largest fun a : Σ i, Option (J i) => contact w (m a.1 a.2) (x a.1)

def atlas (m : Marks M J) (x : I → E) (t : T → M) (a : ∀ i, J i) :=
  charts x t (fun i => m i (some (a i))) (fun i => m i none)

omit [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [Fintype I] [Nonempty I] in
lemma atlas_ne (hr : Regular m x) (ht : ∀ j, t j ≠ 0) (a : ∀ i, J i) :
    ∀ j, atlas m x t a j ≠ 0 := by
  rintro (i|j)
  · exact div_ne_zero (hr i _) (hr i _)
  · exact (map_ne_zero (algebraMap M E)).mpr (ht j)

variable [DecidableEq I] [Fintype T]

def jacobian (m : Marks M J) (x : I → E) (t : T → M) (a : ∀ i, J i) : E :=
  (∏ i, derivative (m i (some (a i))) (m i none) (x i)) * ∏ j, (algebraMap M E (t j))⁻¹

omit [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [Nonempty I] [DecidableEq I] in
lemma jacobian_ne (hm : Separated m) (hr : Regular m x) (ht : ∀ j, t j ≠ 0) (a : ∀ i, J i) :
    jacobian m x t a ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero ((map_ne_zero _).mpr (ht j)))
  exact div_ne_zero ((map_ne_zero _).mpr (hm _ _ _ (by simp))) (mul_ne_zero (hr _ _) (hr _ _))

omit [Nonempty I] in
theorem lower (hu : IsNonarchimedean w) (hw : Trivial w M)
    (hm : Separated m) (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (ht : ∀ j, t j ≠ 0) :
    ∑ i, row w (m i) (x i) ≤ largest (fun a => Real.log (w (jacobian m x t a))) := by
  choose a ha using fun i => best_row hu hw (hm i) (hx i) (hr i)
  refine le_trans ?_ (le_largest _ a)
  simp only [jacobian, map_mul, map_prod, map_inv₀, hw _ (ht _), inv_one, Finset.prod_const_one,
    mul_one]
  rw [Real.log_prod]
  · exact le_of_eq (Finset.sum_congr rfl fun i _ => ha i)
  · intro i _
    exact (w.pos (div_ne_zero ((map_ne_zero _).mpr (hm i _ _ (by simp)))
      (mul_ne_zero (hr _ _) (hr _ _)))).ne'

omit [∀ i, Nonempty (J i)] in
theorem atlas_le (hu : IsNonarchimedean w) (hw : Trivial w M)
    (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (ht : ∀ j, t j ≠ 0) :
    amplitude (fun p : (∀ i, J i) × (I ⊕ T) => Real.log (w (atlas m x t p.1 p.2))) ≤
      unionLog w m x := by
  have hupp (i) (j : Option (J i)) :
      size w (x i) - Real.log (w (form (m i j) (x i))) ≤ unionLog w m x := by
    rw [← contact_eq hw]
    exact le_largest (fun a : Σ i, Option (J i) => contact w (m a.1 a.2) (x a.1)) ⟨i,j⟩
  have hz : 0 ≤ unionLog w m x := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (sub_nonneg.mpr (log_upper hu hw (hx i) (hr i none))).trans (hupp i none)
  refine Finset.sup'_le _ _ ?_
  rintro (_|⟨a,i|j⟩) _
  · exact hz
  · let j := some (a i)
    change |Real.log (w (form (m i j) (x i) / form (m i none) (x i)))| ≤ _
    rw [map_div₀, Real.log_div (w.pos (hr _ _)).ne' (w.pos (hr _ _)).ne']
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_sub_right (log_upper hu hw (hx i) (hr i j)) _).trans (hupp i none),
       (sub_le_sub_right (log_upper hu hw (hx i) (hr i none)) _).trans (hupp i j)⟩
  · change |Real.log (w (algebraMap M E (t j)))| ≤ _
    rw [hw _ (ht j), Real.log_one, abs_zero]
    exact hz

end VojtaGVF.Marked

end MarkedLocal
