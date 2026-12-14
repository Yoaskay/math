module

public import VojtaGVF.LinearSystem
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Cardinal

@[expose] public section
noncomputable section

namespace VojtaGVF.LineDegree

section LineDegree
open Polynomial Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open LinearSystem Projective

variable {K I : Type} [Field K] [CharZero K] [Fintype I]
  {v : AbsoluteValue K ℝ} {x : K} {P : I → ℚ[X]}

/-! At a nonarchimedean place trivial on the constants, a primitive
tuple of univariate polynomials has exactly the expected norm.
This proves the degree assertion used in the example at the start of §2. -/

section General
variable {M : Type} [Field M] [Algebra M K]
omit [CharZero K]

lemma eval_le (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    (p : M[X]) (x : K) : v (aeval x p) ≤ max 1 (v x) ^ p.natDegree := by
  rw [aeval_eq_sum_range]
  refine (hv.apply_sum_le_sup ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).trans
    (Finset.sup'_le _ _ fun i hi => ?_)
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) (hc _)).trans
    ((pow_le_pow_left₀ (v.nonneg _) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

lemma eval_large (hv : IsNonarchimedean v) (hc : BoundedScalars M v)
    {p : M[X]} (hp : p ≠ 0) (hx : 1 < v x) :
    v (aeval x p) = v x ^ p.natDegree := by
  have h := (map_ne_zero (algebraMap M K)).mpr (leadingCoeff_ne_zero.mpr hp)
  have hl : v (algebraMap M K p.leadingCoeff) = 1 := by
    apply (hc _).antisymm
    have t := hc p.leadingCoeff⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ (v.pos h)] at t
    exact t
  rw [aeval_eq_sum_range, Finset.sum_range_succ]
  have he : v (p.coeff p.natDegree • x ^ p.natDegree) = v x ^ p.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, coeff_natDegree, hl, one_mul]
  refine (hv.add_eq_right_of_lt v.map_neg ?_).trans he
  rw [he]
  by_cases hn : p.natDegree = 0
  · simp [hn]
  refine lt_of_le_of_lt (hv.apply_sum_le_sup
    ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)⟩) ((Finset.sup'_lt_iff _).mpr ?_)
  intro i hi
  rw [Algebra.smul_def, map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) (hc _))
    (pow_lt_pow_right₀ hx (Finset.mem_range.mp hi))

end General

lemma unit_ideal (hv : IsNonarchimedean v) (hc : BoundedScalars ℚ v)
    (hP : (1 : ℚ[X]) ∈ Ideal.span (Set.range P)) (hx : v x ≤ 1) :
    1 ≤ normMax v (fun i => aeval x (P i)) := by
  by_contra! h
  have hm : ∀ p ∈ Submodule.span ℚ[X] (Set.range P), v (aeval x p) < 1 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      exact lt_of_le_of_lt (le_ciSup (Set.finite_range (fun i => v (aeval x (P i)))).bddAbove i) h
    | zero => simp
    | add p q _ _ ha hb =>
      rw [map_add]
      exact lt_of_le_of_lt (hv _ _) (max_lt ha hb)
    | smul q p _ hp =>
      rw [smul_eq_mul, map_mul, map_mul]
      have hq := eval_le hv hc q x
      rw [max_eq_left hx, one_pow] at hq
      exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) hq) hp
  simpa using hm 1 hP

theorem primitive_max (hv : IsNonarchimedean v) (hc : BoundedScalars ℚ v)
    (hP : (1 : ℚ[X]) ∈ Ideal.span (Set.range P)) {d : ℕ}
    (hd : ∀ i, (P i).natDegree ≤ d) (ht : ∃ i, P i ≠ 0 ∧ (P i).natDegree = d) (x : K) :
    normMax v (fun i => aeval x (P i)) = max 1 (v x) ^ d := by
  obtain ⟨i,hi,rfl⟩ := ht
  have : Nonempty I := ⟨i⟩
  apply le_antisymm
  · exact ciSup_le fun j => (eval_le hv hc (P j) x).trans (pow_le_pow_right₀ (le_max_left ..) (hd j))
  rcases le_or_gt (v x) 1 with hx|hx
  · rw [max_eq_left hx, one_pow]
    exact unit_ideal hv hc hP hx
  rw [max_eq_right hx.le, ← eval_large hv hc hi hx]
  exact le_ciSup (Set.finite_range (fun j => v (aeval x (P j)))).bddAbove i

end LineDegree

section RationalCurve
open Polynomial Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open LinearSystem Projective

variable {I : Type} [Fintype I]

open Submodule.IsPrincipal
open scoped nonZeroDivisors

theorem countable : Countable (RatFunc ℚ) := by
  have : Countable ℚ[X] := Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  exact (IsLocalization.mk'_surjective ℚ[X]⁰).countable

lemma eval_X (p : ℚ[X]) : aeval (RatFunc.X : RatFunc ℚ) p = algebraMap ℚ[X] (RatFunc ℚ) p := by
  have he : (aeval (RatFunc.X : RatFunc ℚ) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom =
      algebraMap ℚ[X] (RatFunc ℚ) :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      ((aeval_X _).trans RatFunc.algebraMap_X.symm)
  exact DFunLike.congr_fun he p

/-- Clear denominators and remove the common factor, including zero entries. -/
theorem primitive {f : I → RatFunc ℚ} (hf : f ≠ 0) :
    ∃ (a : RatFunc ℚ) (P : I → ℚ[X]) (d : ℕ), a ≠ 0 ∧
      (∀ i, f i = a * aeval RatFunc.X (P i)) ∧
      (1 : ℚ[X]) ∈ Ideal.span (Set.range P) ∧ (∀ i, (P i).natDegree ≤ d) ∧
      ∃ i, P i ≠ 0 ∧ (P i).natDegree = d := by
  classical
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite ℚ[X]⁰ f
  choose Q hQ using hb
  let m := algebraMap ℚ[X] (RatFunc ℚ)
  have nb : m b.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  let J := Ideal.span (Set.range Q)
  let g := generator J
  choose P hP using fun i => (mem_iff_generator_dvd J).mp
    (Ideal.subset_span (Set.mem_range_self i) : Q i ∈ J)
  have eq (i : I) : m g * m (P i) = m b.val * f i := by
    rw [← map_mul, ← hP i]
    exact (hQ i).trans (Algebra.smul_def _ _)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  have ni : m g * m (P i) ≠ 0 := (eq i).trans_ne (mul_ne_zero nb hi)
  have ng : g ≠ 0 := fun h => (left_ne_zero_of_mul ni) (by rw [h,map_zero])
  have nP : Nonempty {i // P i ≠ 0} :=
    ⟨⟨i,fun h => (right_ne_zero_of_mul ni) (by rw [h,map_zero])⟩⟩
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j : {i // P i ≠ 0} => (P j).natDegree)
  refine ⟨m g / m b.val, P, (P j).natDegree, div_ne_zero (left_ne_zero_of_mul ni) nb,
    ?_, ?_, ?_, j.val, j.property, rfl⟩
  · intro k
    rw [eval_X, div_mul_eq_mul_div, eq_div_iff nb, mul_comm]
    exact (eq k).symm
  · have hl : ∀ p ∈ Submodule.span ℚ[X] (Set.range Q),
        ∃ q ∈ Ideal.span (Set.range P), p = g*q := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨k,rfl⟩ := hp
        exact ⟨P k,Ideal.subset_span (Set.mem_range_self k),hP k⟩
      | zero => exact ⟨0,zero_mem _,(mul_zero _).symm⟩
      | add p q _ _ ha hb =>
        obtain ⟨c,hc,rfl⟩ := ha
        obtain ⟨d,hd,rfl⟩ := hb
        exact ⟨c+d,add_mem hc hd,(mul_add ..).symm⟩
      | smul c p _ ha =>
        obtain ⟨q,hq,rfl⟩ := ha
        exact ⟨c*q,Ideal.mul_mem_left _ _ hq,mul_left_comm ..⟩
    obtain ⟨q,hq,he⟩ := hl g (generator_mem J)
    rwa [mul_left_cancel₀ ng (he.symm.trans (mul_one _).symm)] at hq
  · intro k
    by_cases hk : P k = 0
    · simp [hk]
    exact hj ⟨k,hk⟩

end RationalCurve

section RatFuncHeight
open Polynomial Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open LinearSystem Projective Adelic

variable {I : Type} [Fintype I]
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}

def coords (z : RatFunc ℚ) (i : Option Unit) : RatFunc ℚ := i.elim 1 (fun _ => z)

lemma coord_log (v : AbsoluteValue (RatFunc ℚ) ℝ) (z : RatFunc ℚ) :
    logMax v (coords z) = Real.log (max 1 (v z)) := by
  unfold logMax
  congr 1
  have b := (Set.finite_range (fun i => v (coords z i))).bddAbove
  refine le_antisymm (ciSup_le ?_) (max_le ?_ (le_ciSup b (some ())))
  · rintro (_|_)
    · simp [coords]
    · exact le_max_right ..
  · simpa [coords] using le_ciSup b none

/-- The same degree works for every embedding of this one-variable
function field, in all bounded-height sequence fields. -/
theorem degree_formula {f : I → RatFunc ℚ} (hf : f ≠ 0) :
    ∃ d : ℕ, ∀ e : RatFunc ℚ →+* Global.L F hh,
      Global.h hh (e ∘ f) = ↑(d * Global.number hh (e RatFunc.X)) := by
  have := countable
  obtain ⟨a,P,d,ha,hf',hP,hd,ht⟩ := primitive hf
  refine ⟨d,fun e => ?_⟩
  obtain ⟨A,hA,_⟩ := jointSpace hh e (fun _ : Empty => 0) (fun j => j.elim)
  have hb : SmallBase ℚ A := by
    intro q
    rw [show algebraMap ℚ (RatFunc ℚ) q = (q : RatFunc ℚ) from
      DFunLike.congr_fun (Subsingleton.elim _ (Rat.castHom _)) q, map_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  have nc : coords RatFunc.X ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have he : e ∘ coords RatFunc.X =
      fun i : Option Unit => i.elim 1 (fun _ => e RatFunc.X) := by
    funext i
    cases i
    · exact map_one e
    · rfl
  have hn := hA _ (coords RatFunc.X) nc
  rw [he,Global.number_eq] at hn
  rw [hA _ f hf, WithBot.coe_eq_coe.mp hn, ← integral_const_mul]
  apply congrArg (fun t : ℝ => (t : WithBot ℝ))
  have hc : Integrable (fun v => (d:ℝ) * logMax (A.abs v) (coords RatFunc.X)) A.D.μ :=
    (integrable A nc).const_mul d
  conv_rhs => rw [← zero_add (∫ v, _ ∂A.D.μ), ← A.formula a,
    ← integral_add (A.log_integrable a) hc]
  apply integral_congr_ae
  filter_upwards [ae_scalars A hb] with v hv
  rw [← A.log_abs, coord_log]
  have h := primitive_max (A.nonarch v) hv hP hd ht RatFunc.X
  unfold normMax at h
  unfold logMax
  simp only [hf',map_mul, ← Real.mul_iSup_of_nonneg ((A.abs v).nonneg a)]
  rw [h,Real.log_mul ((A.abs v).pos ha).ne'
    (pow_pos (one_pos.trans_le (le_max_left _ _)) _).ne',Real.log_pow]

end RatFuncHeight

/-! Compare the value group on ℚ(T) itself with that of the fibre. -/
section ValueOfX
open Polynomial
open LinearSystem

variable {v : AbsoluteValue (RatFunc ℚ) ℝ}
  (hv : IsNonarchimedean v) (hc : BoundedScalars ℚ v) (hx : v RatFunc.X < 1)

include hv hc hx

lemma unit_value {p : ℚ[X]} (hp : p.coeff 0 ≠ 0) : v (aeval RatFunc.X p) = 1 := by
  have h := (map_ne_zero (algebraMap ℚ (RatFunc ℚ))).mpr hp
  have h₀ : v (algebraMap ℚ (RatFunc ℚ) (p.coeff 0)) = 1 := by
    apply (hc _).antisymm
    have t := hc (p.coeff 0)⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ (v.pos h)] at t
    exact t
  have hb := eval_le hv hc p.divX RatFunc.X
  rw [max_eq_left hx.le,one_pow] at hb
  rw [← p.X_mul_divX_add,map_add,map_mul,aeval_C,aeval_X,hv.add_eq_right_of_lt v.map_neg,h₀]
  rw [h₀,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) hb) hx

lemma polynomial_value {p : ℚ[X]} (hp : p ≠ 0) :
    v (algebraMap ℚ[X] (RatFunc ℚ) p) = v RatFunc.X ^ rootMultiplicity 0 p := by
  obtain ⟨q,he,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero,sub_zero,X_dvd_iff] at he hq
  rw [← eval_X, show aeval RatFunc.X p = aeval (RatFunc.X : RatFunc ℚ)
    (X ^ rootMultiplicity 0 p * q) from congrArg _ he, map_mul,map_pow,aeval_X,
    map_mul,unit_value hv hc hx hq,mul_one,map_pow]

/-- With |T| < 1 the value group on the generated field is cyclic. -/
theorem cyclic :
    {r : ℝ | ∃ a : RatFunc ℚ, a ≠ 0 ∧ Real.log (v a) = r} =
      Set.range (fun m : ℤ => (m:ℝ) * (-Real.log (v RatFunc.X))) := by
  ext r
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨(rootMultiplicity 0 a.denom : ℤ) - rootMultiplicity 0 a.num,?_⟩
    have hn := RatFunc.num_ne_zero ha
    have hd := RatFunc.denom_ne_zero a
    conv_rhs => rw [← a.num_div_denom,map_div₀,Real.log_div
      (v.pos (RatFunc.algebraMap_ne_zero hn)).ne' (v.pos (RatFunc.algebraMap_ne_zero hd)).ne',
      polynomial_value hv hc hx hn,polynomial_value hv hc hx hd,Real.log_pow,Real.log_pow]
    dsimp only
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,mul_neg,sub_mul,neg_sub]
  rintro ⟨m,rfl⟩
  refine ⟨RatFunc.X ^ (-m), zpow_ne_zero _ RatFunc.X_ne_zero, ?_⟩
  dsimp only
  rw [map_zpow₀,Real.log_zpow, Int.cast_neg,neg_mul,mul_neg]

end ValueOfX

end VojtaGVF.LineDegree
