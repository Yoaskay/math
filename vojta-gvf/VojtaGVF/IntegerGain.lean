module

public import VojtaGVF.Preparation
public import VojtaGVF.Selection
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An independent obstruction to (P1) via the relative logarithmic Jacobian
bound. A prime in several coordinates of one row is still charged just once.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.Marked
open Sequences Adelic Pairs Rounding

namespace IntegerGain
variable {A B ι : Type} [Fintype A] [Fintype B]

abbrev arch : Place ℚ := .inf default

lemma int_le (v : FinPlace ℚ) (a : ℤ) : v.place.abv a ≤ 1 := by
  simpa [FinPlace.place] using v.abv_le_one (a : NumberField.RingOfIntegers ℚ)

lemma nat_le (v : FinPlace ℚ) (a : ℕ) : v.place.abv a ≤ 1 := by
  simpa using int_le v (a : ℤ)

def support (g : B → ℕ) : Finset (Place ℚ) :=
  let s := ⋃ b : B, Function.support fun w : Place ℚ => Real.log (w.abv (g b : ℚ))
  (show s.Finite from Set.finite_iUnion fun b => Place.hasFiniteSupport_log (g b : ℚ)).toFinset.erase arch

lemma mem_support {g : B → ℕ} {w : Place ℚ} : w ∈ support g ↔
    w ≠ arch ∧ ∃ b, Real.log (w.abv (g b : ℚ)) ≠ 0 := by
  simp [support, Function.mem_support]

lemma active {g : B → ℕ} {w : Place ℚ} (hw : w ∈ support g) :
    ∃ (v : FinPlace ℚ) (b : B), w = v.place ∧ v.abv (g b : ℚ) < 1 := by
  obtain ⟨h,b,hb⟩ := mem_support.mp hw
  cases w with
  | inf w => exact False.elim (h (congrArg Place.inf (Subsingleton.elim w default)))
  | fin v =>
    exact ⟨v,b,rfl,(nat_le v _).lt_of_ne (fun e => hb (by rw [e, Real.log_one]))⟩

lemma sum_log (g : B → ℕ) (b : B) :
    (∑ w ∈ support g, -Real.log (w.abv (g b : ℚ))) = Real.log (g b : ℝ) := by
  have h := Place.product_formula (g b : ℚ)
  simp only [Place.rat_weight, one_mul] at h
  have h0 : arch ∉ support g := fun h => (mem_support.mp h).1 rfl
  rw [finsum_eq_sum_of_support_subset _ (s := insert arch (support g)) (by
    intro w hw
    by_cases he : w = arch
    · exact Finset.mem_insert.mpr (.inl he)
    exact Finset.mem_insert.mpr (.inr (mem_support.mpr ⟨he,b,hw⟩))), Finset.sum_insert h0] at h
  have he : arch.abv (g b : ℚ) = (g b : ℝ) := by
    simpa [infinity] using infinity_int (g b : ℤ)
  rw [he] at h
  rw [Finset.sum_neg_distrib]
  linarith

lemma charge_le {v : FinPlace ℚ} {m : ℕ} (hm : 0 < m) (h : v.abv (m : ℚ) < 1) :
    step v.place ≤ -Real.log (v.abv (m : ℚ)) := by
  have hp := v.abv.pos (Nat.cast_ne_zero.mpr hm.ne')
  have hu : 1 < v.abv (m : ℚ)⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ hp |>.mpr h
  obtain ⟨n,hn⟩ := v.exists_nat_pow hu.le
  have he : -Real.log (v.abv (m : ℚ)) = n * step v.place := by
    rw [← Real.log_inv, ← map_inv₀, hn, Real.log_pow, step_eq_log]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun e =>
    hu.ne (by rw [hn,e,pow_zero])
  rw [he]
  exact le_mul_of_one_le_left (step_nonneg _) (by exact_mod_cast hn')

omit [Fintype B] in
lemma only_one {g : B → ℕ} (hc : Pairwise fun i j => Nat.Coprime (g i) (g j))
    {v : FinPlace ℚ} {b a : B} (h : v.abv (g b : ℚ) < 1) (ha : a ≠ b) :
    v.abv (g a : ℚ) = 1 := by
  have hp := vp_primitive (primeEquiv v) (hc ha).isCoprime
  have e : max (v.abv (g a : ℚ)) (v.abv (g b : ℚ)) = 1 := by simpa [vp] using hp
  exact (nat_le v _).eq_or_lt.resolve_right fun hl => (max_lt_iff.mpr ⟨hl,h⟩).ne e

lemma divisible {v : FinPlace ℚ} {m d : ℕ} {p : ℤ} (hp : p ≠ 0)
    (h : (m : ℤ) ^ d ∣ p) :
    (d : ℝ) * -Real.log (v.abv (m : ℚ)) ≤ Real.log (v.abv (p : ℚ)⁻¹) := by
  obtain ⟨a,rfl⟩ := h
  have h1 := v.abv.pos (Int.cast_ne_zero.mpr hp)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow] at h1
  have hl := Real.log_le_log h1 (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _)
    (show v.abv (a : ℚ) ≤ 1 from int_le v a))
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_inv₀, map_mul, map_pow, Real.log_inv,
    mul_neg, ← Real.log_pow]
  exact neg_le_neg hl

/-- The set for the selection principle includes infinity exactly once. -/
def window (g : B → ℕ) := insert arch (support g)

lemma covers (g : B → ℕ) (w : Place ℚ) (h : w ∉ window g) (a : ℤ) :
    w.abv (a : ℚ) ≤ 1 := by
  cases w with
  | fin v => exact int_le v a
  | inf v => exact False.elim (h (Finset.mem_insert.mpr
      (.inl (congrArg Place.inf (Subsingleton.elim v default)))))

/-- Finite-stage inequality. The default chart at infinity has denominator
the product of the original coordinates. For a finite prime dividing g_b
choose chart b. Coprimality keeps the window price to one log p. -/
theorem finite_gain {g d : B → ℕ} {p : Option B → ℤ} {z : A → ℤ}
    (hg : ∀ b, 0 < g b) (hc : Pairwise fun i j => Nat.Coprime (g i) (g j))
    (hp : ∀ j, p j ≠ 0) (he : p none = ∏ i, z i)
    (hd : ∀ b, (g b : ℤ) ^ d b ∣ p (some b))
    {ℓ : Place ℚ → ℝ} (hl : ∀ w j, Real.log (w.abv (p j : ℚ)⁻¹) ≤ ℓ w) :
    (∑ b, ((d b : ℝ) - 1) * Real.log (g b : ℝ)) - logSum z ≤
      (∑ w ∈ window g, ℓ w) - Charts.price (window g) := by
  have hinf : -logSum z ≤ ℓ arch := by
    have h := hl arch none
    rw [he, Int.cast_prod, map_inv₀, map_prod, Real.log_inv, Real.log_prod] at h
    · simpa only [logSum, show arch.abv = infinity from rfl, infinity_int] using h
    · intro i hi
      have hz := Finset.prod_ne_zero_iff.mp (show ∏ i, z i ≠ 0 from he ▸ hp none) i hi
      exact (arch.abv.pos (Int.cast_ne_zero.mpr hz)).ne'
  have h0 : arch ∉ support g := fun h => (mem_support.mp h).1 rfl
  unfold Charts.price window
  rw [Finset.sum_insert h0, Finset.sum_insert h0, show step arch = 0 from rfl, zero_add,
    add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_neg_add]
  refine add_le_add hinf ?_
  simp_rw [← sum_log g, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w hw
  obtain ⟨v,b,rfl,h⟩ := active hw
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · have h1 := (divisible (v := v) (hp _) (hd b)).trans (hl v.place _)
    have h2 := charge_le (hg b) h
    change ((d b : ℝ) - 1) * -Real.log (v.abv (g b : ℚ)) ≤ _
    linarith only [h1,h2]
  · intro i _ hi
    change ((d i : ℝ) - 1) * -Real.log (v.abv (g i : ℚ)) = 0
    rw [only_one hc h hi, Real.log_one, neg_zero, mul_zero]

section Jacobian
open Module KaehlerDifferential
variable {K E : Type} [Field K] [Field E] [CharZero E] [Algebra K E] [DecidableEq A]

/-- The relative Jacobian of logarithms after a determinant-one linear
change of coordinates. The derivative of every coefficient vanishes. -/
theorem relative_linear {x : A → E} (hx : IsTranscendenceBasis K x) (U : Matrix A A K)
    (hU : U.det = 1) :
    let y := ((algebraMap K E).mapMatrix U).mulVec x
    relative hx y = (∏ i, y i)⁻¹ ∧ (∏ i, y i) ≠ 0 := by
  let y := ((algebraMap K E).mapMatrix U).mulVec x
  let b := kaehlerBasis hx
  have he (j) : D K E (y j) = ∑ i, algebraMap K E (U j i) • b i := by
    change D K E (∑ i, algebraMap K E (U j i) * x i) = _
    simp only [map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      b, kaehlerBasis_apply]
  have hm : b.toMatrix (fun j => D K E (y j)) = ((algebraMap K E).mapMatrix U).transpose := by
    ext i j
    change b.repr (D K E (y j)) i = algebraMap K E (U j i)
    simp only [he, map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    simp
  have hdet : b.det (fun j => D K E (y j)) = 1 := by
    rw [Basis.det_apply, hm, Matrix.det_transpose, ← RingHom.map_det, hU, map_one]
  constructor
  · change b.det (fun i => (y i)⁻¹ • D K E (y i)) = (∏ i, y i)⁻¹
    rw [AlternatingMap.map_smul_univ, hdet, smul_eq_mul, mul_one, Finset.prod_inv_distrib]
  · refine Finset.prod_ne_zero_iff.mpr fun i _ hi => one_ne_zero (α := E) ?_
    rw [← hdet]
    change y i = 0 at hi
    exact b.det.map_coord_zero i (by rw [hi, map_zero])

end Jacobian

section Transfer
variable {u : Ultrafilter ι} {H : ι → ℝ}

def product {R : Type} [CommRing R] (M : Matrix A A R) (z : A → R) : R :=
  ∏ j, M.mulVec z j

lemma map_product {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (M : Matrix A A R) (z : A → R) :
    f (product M z) = product (f.mapMatrix M) (f ∘ z) := by
  simp only [product, map_prod, RingHom.map_mulVec]
  rfl

def castSeq (u : Ultrafilter ι) : (ι → ℤ) →+* Q u :=
  Ultrafield.mk.comp (RingHom.pi fun i => (Int.castRingHom ℚ).comp (Pi.evalRingHom _ i))

lemma castSeq_apply (z : ι → ℤ) :
    castSeq u z = Ultrafield.mk (fun n => (z n : ℚ)) := rfl

variable [DecidableEq A]

lemma transfer (M : ι → Matrix A A ℤ) (z : ι → A → ℤ)
    (hM : ∀ n, (M n).det = 1) :
    let m := Matrix.of fun i j => castSeq u (fun n => M n i j)
    m.det = 1 ∧ castSeq u (fun n => product (M n) (z n)) = product m (germs u z) := by
  let U : Matrix A A (ι → ℤ) := Matrix.of fun i j n => M n i j
  let a : A → ι → ℤ := fun i n => z n i
  have he (n : ι) : (Pi.evalRingHom _ n).mapMatrix U = M n := rfl
  have hd : U.det = 1 := by
    ext n
    change Pi.evalRingHom _ n U.det = 1
    rw [RingHom.map_det, he, hM]
  have hp : product U a = fun n => product (M n) (z n) := by
    ext n
    change Pi.evalRingHom _ n (product U a) = _
    rw [map_product]
    rfl
  rw [← hp]
  exact ⟨((castSeq u).map_det U).symm.trans (by rw [hd,map_one]),map_product (castSeq u) U a⟩

open IntermediateField

set_option maxHeartbeats 750000 in
/-- Relative charts over the small field, including a representative of
each Jacobian in the original sequence of rational fields. -/
theorem linear_bound [Nonempty B] (hh : Tendsto H u atTop) (z : ι → A → ℤ)
    (hz : AlgebraicIndependent (k hh) (germs u z))
    (hb : ∀ j, ∃ C, ∀ᶠ i in u, height (z i j : ℚ) ≤ C * H i)
    (M : B → ι → Matrix A A ℤ) (hM : ∀ b n, (M b n).det = 1)
    (ht : ∀ b i j, Tiny u H (fun n => (M b n i j : ℚ))) :
    let p (b : B) (n : ι) := product (M b n) (z n)
    (∀ᶠ n in u, ∀ b, p b n ≠ 0) ∧
    Charts.SelectionBound u H (fun j n => (z n j : ℚ))
      (fun w => largest (fun b => Real.log (w.2.abv (p b w.1 : ℚ)⁻¹))) := by
  let E := adjoin (k hh) (Set.range (germs u z))
  let φ : E →+* Q u := E.val.toRingHom
  let x : A → E := fun i => ⟨germs u z i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hx : IsTranscendenceBasis (k hh) x := basis_of_adjoin hz
  let U (b : B) : Matrix A A (k hh) :=
    Matrix.of fun i j => ⟨castSeq u (fun n => M b n i j), mk_mem_small.mpr (ht b i j)⟩
  let f (b : B) := ((algebraMap (k hh) E).mapMatrix (U b)).mulVec x
  let p (b : B) (n : ι) := product (M b n) (z n)
  have hj (b) : relative hx (f b) = (∏ i, f b i)⁻¹ ∧ (∏ i, f b i) ≠ 0 := by
    apply relative_linear
    apply (k hh).subtype.injective
    rw [RingHom.map_det, map_one]
    exact (transfer (u := u) (M b) z (hM b)).1
  have hp (b) : castSeq u (p b) = φ (∏ i, f b i) := by
    change _ = φ (product ((algebraMap (k hh) E).mapMatrix (U b)) x)
    rw [map_product]
    exact (transfer (u := u) (M b) z (hM b)).2
  refine ⟨eventually_all.mpr fun b => ?_, ?_⟩
  · have hn : castSeq u (p b) ≠ 0 := by rw [hp]; exact (map_ne_zero φ).mpr (hj b).2
    rw [castSeq_apply, Ultrafield.mk_ne_zero] at hn
    exact hn.mono fun n h => Int.cast_ne_zero.mp h
  let P : Adelic.Extension φ E (Adelic.Rational ι) :=
    { ψ := φ
      lift := fun a => by simpa only [Algebra.algebraMap_self_apply] using Ultrafield.mk_rep (φ a)
      w := fun w => w.2.abv
      extends_abv := fun _ _ => rfl }
  have hn (b) : relative hx (f b) ≠ 0 := (hj b).1.trans_ne (inv_ne_zero (hj b).2)
  let J (b : B) (n : ι) := (p b n : ℚ)⁻¹
  have he (b) : Ultrafield.mk (J b) = φ (relative hx (f b)) := by
    rw [(hj b).1, map_inv₀, ← hp]
    exact Ultrafield.mk_inv _
  exact Charts.jacobian (X := fun j n => (z n j : ℚ)) (J := J) (φ := φ) hx hh
    (fun a => a.property) P f hn (fun _ => rfl) he hb

end Transfer

variable {u : Ultrafilter ι} {H : ι → ℝ} {z : ι → A → ℤ}
  {w : A → ℝ} {v : B → ℝ} {g : ι → B → ℕ}

omit [Fintype A] in
lemma size_bound (hh : Tendsto H u atTop) (h : AlgebraicIndependent (k hh) (germs u z))
    (hw : ∀ j, Tendsto (fun n => Real.log ‖z n j‖ / H n) u (𝓝 (w j))) (j : A) :
    ∃ C, ∀ᶠ n in u, height (z n j : ℚ) ≤ C * H n := by
  refine ⟨w j + 1, ?_⟩
  have he : ∀ᶠ n in u, (z n j : ℚ) ≠ 0 := Ultrafield.mk_ne_zero.mp (h.ne_zero j)
  filter_upwards [he, hh.eventually (eventually_gt_atTop 0),
    (hw j).eventually_lt_const (lt_add_one _)] with n hn hp hl
  have ht : 1 ≤ ‖z n j‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hn)
  rw [height_intCast, max_eq_right ht]
  exact (div_lt_iff₀ hp).mp hl |>.le

/-- No positive gain. The set of primes on which we switch may change
at every stage. Only its labels and the exponents have to be fixed. -/
theorem obstruction [DecidableEq A] (hh : Tendsto H u atTop)
    (hz : AlgebraicIndependent (k hh) (germs u z))
    (hw : ∀ j, Tendsto (fun n => Real.log ‖z n j‖ / H n) u (𝓝 (w j)))
    (hv : ∀ b, Tendsto (fun n => Real.log (g n b : ℝ) / H n) u (𝓝 (v b)))
    (M : B → ι → Matrix A A ℤ) (hM : ∀ b n, (M b n).det = 1)
    (ht : ∀ b i j, Tiny u H (fun n => (M b n i j : ℚ))) (d : B → ℕ)
    (hd : ∀ᶠ n in u, (∀ b, 0 < g n b) ∧ Pairwise (fun i j => Nat.Coprime (g n i) (g n j)) ∧
      ∀ b, (g n b : ℤ) ^ d b ∣ product (M b n) (z n)) :
    (∑ b, ((d b : ℝ) - 1) * v b) ≤ ∑ j, w j := by
  let U : Option B → ι → Matrix A A ℤ := fun o => o.elim (fun _ => 1) M
  have hU (j : Option B) (n : ι) : (U j n).det = 1 := by
    cases j with
    | none => exact Matrix.det_one
    | some b => exact hM b n
  have hs (b) (i j : A) : Tiny u H (fun n => (U b n i j : ℚ)) := by
    cases b with
    | none => exact hh.const_div_atTop (height (((1 : Matrix A A ℤ) i j : ℤ) : ℚ))
    | some b => exact ht b i j
  obtain ⟨hp,h⟩ := linear_bound hh z hz (size_bound hh hz hw) U hU hs
  refine sub_nonpos.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  apply le_of_tendsto ((tendsto_finsetSum _ fun b _ =>
    (hv b).const_mul ((d b : ℝ) - 1)).sub (tendsto_finsetSum _ fun i _ => hw i))
  filter_upwards [hp,hd,h.uniform ε hε, hh.eventually (eventually_gt_atTop 0)] with n hn ht' hy hH
  have hle := hy (window (g n)) (fun w h i => covers _ w h _)
  have h0 : product (U none n) (z n) = ∏ j, z n j := by
    change product (1 : Matrix A A ℤ) _ = _
    rw [product, Matrix.one_mulVec]
  have hb := finite_gain (d := d) (p := fun j => product (U j n) (z n))
    ht'.1 ht'.2.1 hn h0 ht'.2.2
    (ℓ := fun w => largest fun j => Real.log (w.abv ((product (U j n) (z n) : ℤ) : ℚ)⁻¹))
    (fun w j => le_largest (fun b => Real.log (w.abv ((product (U b n) (z n) : ℤ) : ℚ)⁻¹)) j)
  simp only [← mul_div_assoc, ← Finset.sum_div, ← sub_div]
  apply (div_le_iff₀ hH).mpr
  exact hb.trans ((sub_le_iff_le_add).mpr (hle.trans_eq (add_comm ..)))

end IntegerGain

end VojtaGVF.Marked
