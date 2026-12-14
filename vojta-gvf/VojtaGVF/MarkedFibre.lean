module

public import VojtaGVF.SplitPolynomial
public import VojtaGVF.LineDegree
public import VojtaGVF.Marked
import VojtaGVF.Lower
import all VojtaGVF.MarkedLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
§4 on the degeneration space. Pass to split markings by polynomial
maps over M, keeping the union of the contacts in all coordinates.
At the last step the truncated *excess* is monotone, so we can discard
the extra components of the reduced inverse image.
-/

@[expose] public section
noncomputable section
open Polynomial Filter Topology MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.Marked

variable {M K I : Type} [Field M] [Field K] [Algebra M K] {p : I → M[X]}
  {x : I → K}

/-- Apply a nonconstant polynomial over the small field in each coordinate. -/
theorem polynomial_basis [CharZero M] [CharZero K] [Fintype I]
    (hx : IsTranscendenceBasis M x) (hp : ∀ i, 0 < (p i).natDegree) :
    IsTranscendenceBasis M (fun i => aeval (x i) (p i)) := by
  classical
  rw [Bonus.basis_iff hx, Bonus.ordinary]
  have h : D M K ∘ (fun i => aeval (x i) (p i)) =
      (fun i => aeval (x i) (p i).derivative • kaehlerBasis hx i) := by
    funext i
    rw [Function.comp_apply,Derivation.map_aeval,kaehlerBasis_apply]
  rw [h,AlternatingMap.map_smul_univ,Basis.det_self,smul_eq_mul,mul_one]
  exact Finset.prod_ne_zero_iff.mpr fun i _ he =>
    hx.1.transcendental i ⟨_,derivative_ne_zero.mpr (hp i).ne',he⟩

def splitMarks (s : ∀ i, SplitFibre (p i)) : Marks M (fun i => ↥(s i).S)
  | _, none => (0,1)
  | _, some b => (1,-b.val)

lemma separated_split (s : ∀ i, SplitFibre (p i)) : Separated (splitMarks s) := by
  intro i j k h
  cases j <;> cases k <;> simp_all [splitMarks, delta,neg_add_eq_zero]
  exact fun h' => h h'.symm

/-- Local height of the finite part cut out by q, with infinity included
exactly when e is true. We always evaluate away from the divisor. -/
def degreeAt (q : M[X]) (e : Bool) : ℕ := q.natDegree + e.toNat

def divisorDepth (w : AbsoluteValue K ℝ) (q : M[X]) (e : Bool) (z : K) : ℝ :=
  degreeAt q e * size w z - Real.log (w (aeval z q))

variable {w : AbsoluteValue K ℝ} {z : K}

lemma size_eq (w : AbsoluteValue K ℝ) (z : K) :
    size w z = Real.log (max 1 (w z)) := by
  rcases le_total (w z) 1 with h|h
  · rw [max_eq_left h,Real.log_one,size,max_eq_left (Real.log_nonpos (w.nonneg _) h)]
  rw [max_eq_right h,size,max_eq_right (Real.log_nonneg h)]

lemma size_eval (hu : IsNonarchimedean w) (hw : Trivial w M)
    {q : M[X]} (hq : q ≠ 0) (z : K) :
    size w (aeval z q) = (q.natDegree : ℝ) * size w z := by
  rw [size_eq,size_eq,← Real.log_pow]
  rcases le_or_gt (w z) 1 with h|h
  · have hq' := LineDegree.eval_le hu (trivial_le hw) q z
    rw [max_eq_left h,one_pow] at hq' ⊢
    rw [max_eq_left hq']
  rw [LineDegree.eval_large hu (trivial_le hw) hq h,max_eq_right h.le,
    max_eq_right (one_le_pow₀ h.le)]

lemma depth_nonneg (hu : IsNonarchimedean w) (hw : Trivial w M)
    {q : M[X]} (hq : q ≠ 0) (e : Bool) (z : K) : 0 ≤ divisorDepth w q e z := by
  rw [divisorDepth,sub_nonneg]
  exact (le_max_right 0 _).trans <| (size_eval hu hw hq z).le.trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (le_max_left ..)

lemma depth_mono (hu : IsNonarchimedean w) (hw : Trivial w M)
    (hz : Transcendental M z) {q r : M[X]} (hr : r ≠ 0) (hd : q ∣ r) (e : Bool) :
    divisorDepth w q e z ≤ divisorDepth w r true z := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨hq,ha⟩ := mul_ne_zero_iff.mp hr
  have he (f : M[X]) (hf : f ≠ 0) : w (aeval z f) ≠ 0 :=
    (w.pos (fun h => hz ⟨f,hf,h⟩)).ne'
  have h := depth_nonneg hu hw ha (!e) z
  unfold divisorDepth degreeAt at h ⊢
  rw [map_mul,map_mul,Real.log_mul (he _ hq) (he _ ha),natDegree_mul hq ha]
  cases e <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h ⊢ <;> linarith

lemma depth_of_contact (hu : IsNonarchimedean w) (hw : Trivial w M)
    (hz : Transcendental M z) {q : M[X]} (s : SplitFibre q)
    {j : Option ↥s.S}
    (h : (0 : ℝ) < contact w (match j with | none => (0,1) | some b => (1,-b.val) : M × M)
      (aeval z s.R)) : 0 < divisorDepth w s.E true z := by
  rcases lt_or_ge 1 (w z) with hz'|hz'
  · have hw' := LineDegree.eval_large hu (trivial_le hw) s.E_ne hz'
    rw [divisorDepth,degreeAt,Bool.toNat_true,Nat.cast_add,Nat.cast_one,hw',Real.log_pow,
      size,max_eq_right (Real.log_nonneg hz'.le)]
    linarith [Real.log_pos hz']
  have integral (f : M[X]) : w (aeval z f) ≤ 1 := by
    simpa only [max_eq_left hz',one_pow] using LineDegree.eval_le hu (trivial_le hw) f z
  rw [contact_eq hw, size, max_eq_left (Real.log_nonpos (w.nonneg _) (integral s.R))] at h
  cases j with
  | none => simp [form] at h
  | some b =>
    have hv : w (aeval z (s.R - C b.val)) < 1 := by
      simp only [form,map_one,one_mul,map_neg] at h
      rw [map_sub,aeval_C,sub_eq_add_neg]
      exact lt_of_not_ge fun hh => by linarith [Real.log_nonneg hh]
    obtain ⟨m,a,he⟩ := s.covers b.val b.property
    have he' : w (aeval z s.E) < 1 := by
      by_contra! h'
      have hl := one_le_pow₀ (n := m) h'
      rw [← map_pow,← map_pow,he,map_mul,map_mul] at hl
      exact hv.not_ge (hl.trans (mul_le_of_le_one_right (w.nonneg _) (integral a)))
    rw [divisorDepth,size,max_eq_left (Real.log_nonpos (w.nonneg _) hz'),mul_zero,sub_pos]
    exact Real.log_neg (w.pos (fun h' => hz ⟨_,s.E_ne,h'⟩)) he'

variable [Fintype I]

/-- Total depth at one place. The truncation will be applied only after summing. -/
def total (w : AbsoluteValue K ℝ) (p : I → M[X]) (e : I → Bool) (x : I → K) :=
  ∑ i, divisorDepth w (p i) (e i) (x i)

lemma total_nonneg (hu : IsNonarchimedean w) (hw : Trivial w M)
    (hp : ∀ i, p i ≠ 0) (e : I → Bool) (x : I → K) :
    0 ≤ total w p e x :=
  Finset.sum_nonneg fun i _ => depth_nonneg hu hw (hp i) _ _

lemma split_contact [Nonempty I] (hu : IsNonarchimedean w) (hw : Trivial w M)
    (hx : AlgebraicIndependent M x) (s : ∀ i, SplitFibre (p i))
    (hc : 0 < unionLog w (splitMarks s) (fun i => aeval (x i) (s i).R)) :
    0 < total w (fun i => (s i).E) (fun _ => true) x := by
  unfold unionLog at hc
  obtain ⟨⟨i,j⟩,he⟩ := largest_eq (fun a : Σ i, Option ↥(s i).S =>
    contact w (splitMarks s a.1 a.2) (aeval (x a.1) (s a.1).R))
  rw [he] at hc
  refine Finset.sum_pos' (fun k _ => depth_nonneg hu hw (s k).E_ne _ _)
    ⟨i,Finset.mem_univ _,depth_of_contact hu hw (hx.transcendental i) (s i) (j := j) ?_⟩
  cases j <;> exact hc

open scoped ENNReal

lemma excess_mono {a b : ℝ} (h : 0 ≤ a) (hab : a ≤ b) (g : ℝ≥0∞) :
    a - cutoff a g ≤ b - cutoff b g := by
  by_cases hg : g = ⊤
  · simp [hg,cutoff,ENNReal.toReal_ofReal h,ENNReal.toReal_ofReal (h.trans hab)]
  rw [← ENNReal.ofReal_toReal hg,cutoff_ofReal h ENNReal.toReal_nonneg,
    cutoff_ofReal (h.trans hab) ENNReal.toReal_nonneg]
  rcases le_total g.toReal a with h'|h'
  · rw [min_eq_right h',min_eq_right (h'.trans hab)]
    exact sub_le_sub_right hab _
  rw [min_eq_left h',sub_self]
  exact sub_nonneg.mpr (min_le_left ..)

variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : K →+* Ultrafield u (fun _ => ℚ)} (L : ArithmeticLimit u H (fun _ => ℚ) φ)

local notation "Z" => (Σ _ : ι, Place ℚ)

def finiteDepth (p : I → M[X]) (e : I → Bool) (x : I → ι → ℚ) (y : I → ι → ℚ)
    (z : Z) : ℝ :=
  ∑ i, ((degreeAt (p i) (e i) : ℝ) * size z.2.abv (x i z.1) - Real.log (z.2.abv (y i z.1)))

/-- Representatives of the evaluated polynomial values suffice. -/
theorem total_test (e : I → Bool) {X Y : I → ι → ℚ}
    (hX : ∀ i, Ultrafield.mk (X i) = φ (x i))
    (hY : ∀ i, Ultrafield.mk (Y i) = φ (aeval (x i) (p i))) :
    Joint.Test L (finiteDepth p e X Y) (fun v => total (L.G.abs v) p e x) := by
  classical
  unfold finiteDepth total divisorDepth
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Joint.Test.zero L
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((((Joint.Test.zero L).max (Joint.Test.log L (hX i))).mul_nat _).sub
      (Joint.Test.log L (hY i))).add ih

lemma total_integrable (p : I → M[X]) (e : I → Bool) (x : I → K) :
    Integrable (fun v => total (L.G.abs v) p e x) L.G.μ ∧
    Integrable (fun v => cutoff (total (L.G.abs v) p e x) (Joint.gap L v)) L.G.μ := by
  have ht := total_test L e (fun i => Ultrafield.mk_rep (φ (x i)))
    (fun i => Ultrafield.mk_rep (φ (aeval (x i) (p i))))
  exact ⟨ht.integral.1, ht.truncated.integral.1⟩

lemma integral_total (p : I → M[X]) (e : I → Bool) (x : I → K) :
    (∫ v, total (L.G.abs v) p e x ∂L.G.μ) =
      ∑ i, (degreeAt (p i) (e i) : ℝ) * ∫ v, size (L.G.abs v) (x i) ∂L.G.μ := by
  have hi (i : I) : Integrable (fun v => size (L.G.abs v) (x i)) L.G.μ :=
    ((Joint.Test.zero L).max (Joint.Test.log L (Ultrafield.mk_rep (φ (x i))))).integral.1
  unfold total divisorDepth
  rw [integral_finsetSum]
  case hf => exact fun i _ => ((hi i).const_mul _).sub (L.G.integrable _)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub ((hi i).const_mul _) (L.G.integrable _),L.G.prod_eq,
    sub_zero,integral_const_mul]

def chargeHeight (p : I → M[X]) (e : I → Bool) (x : I → K) : ℝ :=
  ∑ i, ((degreeAt (p i) (e i) : ℝ) - 2) * ∫ v, size (L.G.abs v) (x i) ∂L.G.μ

def jointCount (p : I → M[X]) (e : I → Bool) (x : I → K) : ℝ :=
  ∫ v, cutoff (total (L.G.abs v) p e x) (Joint.gap L v) ∂L.G.μ

lemma charge_sub (p : I → M[X]) (e : I → Bool) (x : I → K) :
    chargeHeight L p e x - jointCount L p e x =
      (∫ v, total (L.G.abs v) p e x -
        cutoff (total (L.G.abs v) p e x) (Joint.gap L v) ∂L.G.μ) -
      ∑ i, 2 * ∫ v, size (L.G.abs v) (x i) ∂L.G.μ := by
  obtain ⟨hi,hc⟩ := total_integrable L p e x
  rw [integral_sub hi hc,integral_total,sub_right_comm,← Finset.sum_sub_distrib]
  unfold chargeHeight jointCount
  simp_rw [sub_mul]

section DivisorTests
section
omit [Fintype I]

/-- Specialize the coefficients of q first, then evaluate on the sequence X. -/
def valueSequence (φ : K →+* Ultrafield u (fun _ => ℚ)) (q : M[X]) (X : ι → ℚ) : ι → ℚ :=
  ∑ j ∈ Finset.range (q.natDegree + 1), (φ (algebraMap M K (q.coeff j))).rep * X ^ j

lemma mk_value (q : M[X]) {X : ι → ℚ} (hX : Ultrafield.mk X = φ z) :
    Ultrafield.mk (valueSequence φ q X) = φ (aeval z q) := by
  rw [valueSequence,map_sum,aeval_eq_sum_range,map_sum]
  simp only [Algebra.smul_def,map_mul,Ultrafield.mk_rep,map_pow,hX]

def coeffsAt (φ : K →+* Ultrafield u (fun _ => ℚ)) (q : M[X]) (n : ι) :
    Fin (q.natDegree + 1) → ℚ :=
  fun j => (φ (algebraMap M K (q.coeff j))).rep n

private lemma coeffs_ne {q : M[X]} (h : q ≠ 0) :
    (fun j : Fin (q.natDegree + 1) => algebraMap M K (q.coeff j)) ≠ 0 := by
  intro he
  have hv : algebraMap M K q.leadingCoeff = 0 := congrFun he (Fin.last _)
  exact h (leadingCoeff_eq_zero.mp ((map_eq_zero _).mp hv))

/-- The finite-stage projective reduction test for the homogenizations
of the pᵢ, multiplied by the coordinate at infinity when eᵢ is true. -/
def meets (φ : K →+* Ultrafield u (fun _ => ℚ))
    (p : I → M[X]) (e : I → Bool) (X : I → ι → ℚ) (n : ι) (w : Place ℚ) :=
  ∃ i, w.abv (valueSequence φ (p i) (X i) n) <
    Projective.normMax w.abv (coeffsAt φ (p i) n) *
      max 1 (w.abv (X i n)) ^ degreeAt (p i) (e i)

end

variable [Nonempty I]

def localUnion (w : AbsoluteValue K ℝ) (p : I → M[X]) (e : I → Bool) (x : I → K) :=
  largest fun i =>
    logMax w (fun j : Fin ((p i).natDegree + 1) => algebraMap M K ((p i).coeff j))
      + (degreeAt (p i) (e i) : ℝ) * size w (x i) - Real.log (w (aeval (x i) (p i)))

def finiteUnion (φ : K →+* Ultrafield u (fun _ => ℚ))
    (p : I → M[X]) (e : I → Bool) (X : I → ι → ℚ) (z : Z) :=
  largest fun i => logMax z.2.abv (coeffsAt φ (p i) z.1)
    + (degreeAt (p i) (e i) : ℝ) * size z.2.abv (X i z.1)
    - Real.log (z.2.abv (valueSequence φ (p i) (X i) z.1))

lemma union_test (hp : ∀ i, p i ≠ 0) (e : I → Bool)
    {X : I → ι → ℚ} (hX : ∀ i, Ultrafield.mk (X i) = φ (x i)) :
    Joint.Test L (finiteUnion φ p e X) (fun v => localUnion (L.G.abs v) p e x) := by
  refine Joint.Test.sup fun i => ?_
  have hc := Joint.logMaxTest L (coeffs_ne (hp i)) (X := fun j n => coeffsAt φ (p i) n j)
    (fun _ => Ultrafield.mk_rep _)
  exact (hc.add (((Joint.Test.zero L).max (Joint.Test.log L (hX i))).mul_nat _)).sub
    (Joint.Test.log L (mk_value (p i) (hX i)))

lemma total_support {w : AbsoluteValue K ℝ} (hw : Trivial w M)
    (p : I → M[X]) (e : I → Bool) (x : I → K)
    (h : 0 < total w p e x) : 0 < localUnion w p e x := by
  by_contra! h'
  apply h.not_ge
  refine Finset.sum_nonpos fun i _ => ?_
  have hl := (le_largest _ i).trans h'
  have he : logMax w
      (fun j : Fin ((p i).natDegree + 1) => algebraMap M K ((p i).coeff j)) = 0 := by
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite
      (f := fun j : Fin ((p i).natDegree + 1) => w (algebraMap M K ((p i).coeff j)))
    rw [logMax,← hj]
    by_cases hc : (p i).coeff j = 0
    · simp [hc]
    rw [hw _ hc,Real.log_one]
  simpa only [he,zero_add,divisorDepth] using hl

omit [Fintype I] [Nonempty I] in
lemma regular_divisors (hx : AlgebraicIndependent M x) (hp : ∀ i, p i ≠ 0)
    {X : I → ι → ℚ} (hX : ∀ i, Ultrafield.mk (X i) = φ (x i)) (i : I) :
    ∀ᶠ n in u, coeffsAt φ (p i) n ≠ 0 ∧ valueSequence φ (p i) (X i) n ≠ 0 := by
  refine Eventually.and (Projective.nonzero_specializes (φ := φ) (coeffs_ne (hp i))
    (X := fun j n => coeffsAt φ (p i) n j) (fun _ => Ultrafield.mk_rep _)) ?_
  apply Ultrafield.mk_ne_zero.mp
  rw [mk_value _ (hX i)]
  exact (_root_.map_ne_zero _).mpr fun h => hx.transcendental i ⟨_,hp i,h⟩

lemma meets_iff {X : I → ι → ℚ} {n : ι}
    (h : ∀ i, coeffsAt φ (p i) n ≠ 0 ∧ valueSequence φ (p i) (X i) n ≠ 0)
    (e : I → Bool) (w : Place ℚ) :
    meets φ p e X n w ↔ 0 < finiteUnion φ p e X ⟨n,w⟩ := by
  let c (i : I) := logMax w.abv (coeffsAt φ (p i) n)
    + (degreeAt (p i) (e i) : ℝ) * size w.abv (X i n)
    - Real.log (w.abv (valueSequence φ (p i) (X i) n))
  have he (i : I) : w.abv (valueSequence φ (p i) (X i) n) <
      Projective.normMax w.abv (coeffsAt φ (p i) n) *
        max 1 (w.abv (X i n)) ^ degreeAt (p i) (e i) ↔ 0 < c i := by
    have ha := Projective.pos w.abv (h i).1
    have hb : 0 < max 1 (w.abv (X i n)) := one_pos.trans_le (le_max_left ..)
    dsimp only [c]
    rw [← Real.log_lt_log_iff (w.abv.pos (h i).2) (mul_pos ha (pow_pos hb _)),
      Real.log_mul ha.ne' (pow_pos hb _).ne',Real.log_pow,size_eq,sub_pos]
    rfl
  change _ ↔ 0 < largest c
  constructor
  · rintro ⟨i,hi⟩
    exact ((he i).mp hi).trans_le (le_largest c i)
  · obtain ⟨i,hi⟩ := largest_eq c
    rw [hi]
    exact fun hh => ⟨i,(he i).mpr hh⟩

open scoped Classical in
def divisorRadical (φ : K →+* Ultrafield u (fun _ => ℚ))
    (p : I → M[X]) (e : I → Bool) (X : I → ι → ℚ) (n : ι) : ℝ :=
  ∑ᶠ w : Place ℚ, if meets φ p e X n w then step w else 0

end DivisorTests

variable [Countable M]
  (hs : ∀ a : M, Tendsto (fun n => height ((φ (algebraMap M K a)).rep n) / H n) u (𝓝 0))

include hs in
/-- Removing any extra components (including infinity) is allowed. -/
theorem remove_extra (hx : AlgebraicIndependent M x) {r : I → M[X]}
    (hr : ∀ i, r i ≠ 0) (hd : ∀ i, p i ∣ r i) (e : I → Bool)
    (h : chargeHeight L r (fun _ => true) x ≤ jointCount L r (fun _ => true) x) :
    chargeHeight L p e x ≤ jointCount L p e x := by
  obtain ⟨hi,hc⟩ := total_integrable L p e x
  obtain ⟨hj,hd'⟩ := total_integrable L r (fun _ => true) x
  rw [← sub_nonpos,charge_sub] at h ⊢
  refine le_trans (sub_le_sub ?_ le_rfl) h
  refine integral_mono_ae (hi.sub hc) (hj.sub hd') ?_
  filter_upwards [trivial_ae L hs] with v hv
  refine excess_mono (total_nonneg (L.G.nonarch v) hv
    (fun i => ne_zero_of_dvd_ne_zero (hr i) (hd i)) e x) ?_ _
  exact Finset.sum_le_sum fun i _ =>
    depth_mono (L.G.nonarch v) hv (hx.transcendental i) (hr i) (hd i) _

include hs in
lemma ramification (s : ∀ i, SplitFibre (p i)) (x : I → K) :
    chargeHeight L (fun i => (s i).E) (fun _ => true) x =
      weighted (fun i => ↥(s i).S) (fun i =>
        ∫ v, Joint.positiveLog L (aeval (x i) (s i).R) v ∂L.G.μ) := by
  unfold chargeHeight weighted
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (∫ v, Joint.positiveLog L (aeval (x i) (s i).R) v ∂L.G.μ) =
      ((s i).R.natDegree : ℝ) * ∫ v, size (L.G.abs v) (x i) ∂L.G.μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [trivial_ae L hs] with v hv
    exact size_eval (L.G.nonarch v) hv (ne_zero_of_natDegree_gt (s i).degree) _
  simp only [degreeAt,(s i).size,Bool.toNat_true,he,Fintype.card_coe]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (Finset.card_pos.mpr (s i).marks),Nat.cast_one]
  ring

variable [Nonempty I] [CharZero M] [CharZero K]
  [Algebra.EssFiniteType ℚ M] [Algebra.EssFiniteType ℚ K]
  (hh : Tendsto H u atTop)
  (hb : ∀ z, ∃ C, ∀ᶠ n in u, height ((φ z).rep n) ≤ C * H n)

include hh hb hs in
/-- Apply the moving marked-line inequality to Rᵢ(xᵢ) and pull back. -/
theorem split_bound (hx : IsTranscendenceBasis M x) (s : ∀ i, SplitFibre (p i)) :
    chargeHeight L (fun i => (s i).E) (fun _ => true) x ≤
      jointCount L (fun i => (s i).E) (fun _ => true) x := by
  classical
  let y (i : I) := aeval (x i) (s i).R
  let m := splitMarks s
  have hy : IsTranscendenceBasis M y := polynomial_basis hx (p := fun i => (s i).R)
    (fun i => (s i).degree)
  let X (n : ι) (i : I) := (φ (y i)).rep n
  have hX : ∀ i, Ultrafield.mk (fun n => X n i) = φ (y i) := fun _ => Ultrafield.mk_rep _
  let P (n : ι) : Marks ℚ (fun i => ↥(s i).S) := fun i j =>
    ((φ (algebraMap M K (m i j).1)).rep n, (φ (algebraMap M K (m i j).2)).rep n)
  have hp : Represents φ m P := by
    intro i j b
    cases b <;> exact Ultrafield.mk_rep _
  have : ∀ i, Nonempty ↥(s i).S := fun i => (s i).marks.to_subtype
  obtain ⟨T,_,t,ht⟩ := finite_basis M
  rw [ramification L hs s x]
  refine (integralBound L hh hb hs ht hy (separated_split s) hp hX).trans ?_
  have hm := unionTest L ((separated_split s).regular hy.1) hp hX
  have he := total_test L (fun _ => true) (fun i => Ultrafield.mk_rep (φ (x i)))
    (p := fun i => (s i).E) (fun i => Ultrafield.mk_rep (φ (aeval (x i) (s i).E)))
  refine hm.support_mono he ?_
  filter_upwards [trivial_ae L hs] with v hv
  exact split_contact (L.G.nonarch v) hv hx.1 s

include hh hb hs in
/-- Simultaneous counting for arbitrary reduced divisors on the lines,
allowing an independent choice of whether to include ∞ on each one. -/
theorem nonsplit (hx : IsTranscendenceBasis M x)
    (hp : ∀ i, Squarefree (p i)) (e : I → Bool) :
    chargeHeight L p e x ≤ jointCount L p e x := by
  let s := fun i => Classical.choice (split_fibre (p i) (hp i).ne_zero)
  exact remove_extra L hs hx.1 (fun i => (s i).E_ne) (fun i => (s i).divides (hp i)) e
    (split_bound L hs hh hb hx s)

include hh hb hs in
/-- Sequence form using projective reduction. Each prime contributes
either zero or one step, even when it meets several of the divisors. -/
theorem nonsplit_limit (hx : IsTranscendenceBasis M x)
    (hp : ∀ i, Squarefree (p i)) (e : I → Bool)
    {X : I → ι → ℚ} (hX : ∀ i, Ultrafield.mk (X i) = φ (x i)) :
    ∃ h : I → ℝ, ∃ r : ℝ,
      (∀ i, Tendsto (fun n => height (X i n) / H n) u (𝓝 (h i))) ∧
      Tendsto (fun n => divisorRadical φ p e X n / H n) u (𝓝 r) ∧
      (∑ i, ((degreeAt (p i) (e i) : ℝ) - 2) * h i) ≤ r := by
  classical
  have := countableField K
  obtain ⟨A⟩ := Adelic.ordinary hh φ hb
  let L := A.asLimit
  have hne (i) := (hp i).ne_zero
  have hg := union_test L hne e hX
  have ht := total_test L e hX (p := p) (fun i => mk_value (p i) (hX i))
  have hl := (Joint.countIntegral hg).2
  simp only [Place.rat_weight,one_mul] at hl
  refine ⟨_,_,fun i => (Joint.numberHeight L (hX i)).2,hl.congr' ?_,?_⟩
  · filter_upwards [eventually_all.mpr (regular_divisors hx.1 hne hX)] with n hn
    simp only [divisorRadical,Joint.once,meets_iff hn]
  refine (nonsplit L hs hh hb hx hp e).trans (ht.support_mono hg ?_)
  filter_upwards [trivial_ae L hs] with v hv
  exact total_support hv _ _ _

end VojtaGVF.Marked
