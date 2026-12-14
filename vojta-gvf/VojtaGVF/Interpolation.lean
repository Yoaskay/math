module

public import VojtaGVF.Lower
import all OAI.NumberTheory.Vojta.Unbounded.Switch.MonicInterpolation
import all OAI.NumberTheory.Vojta.Unbounded.Switch.ElementaryInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.CriticalValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Function
open Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded.Switch

namespace VojtaGVF.Bonus

variable {I M K : Type} [Field M] [Field K] [Algebra M K] [CharZero M] [CharZero K]
  [Fintype I] [DecidableEq I]
  {x y : I → K} {i j : I} {O : ValuationSubring K}

section Monic

omit [Fintype I] [CharZero K] [CharZero M] [DecidableEq I] in
private lemma rest_le (hM : ∀ c, algebraMap M K c ∈ O)
    (hx : ∀ a, a ≠ i → x a ∈ O) : ∀ a ∈ rest M x i, a ∈ O := by
  have h : rest M x i ≤ ⟨O.toSubsemiring,hM⟩ := Algebra.adjoin_le (by
    rintro _ ⟨a,ha,rfl⟩
    exact hx a ha)
  exact fun _ ha => h ha

omit [Fintype I] [CharZero K] [CharZero M] [DecidableEq I] in
private lemma scaled_trans (hy : AlgebraicIndependent M y) {s : K}
    (hs : s ∈ rest M y i) (hne : s ≠ 0) :
    Transcendental (rest M y i) (s * y i) := by
  have ht : Transcendental (rest M y i) (y i) :=
    hy.transcendental_adjoin (s := {k | k ≠ i}) (by simp)
  let a : rest M y i := ⟨s,hs⟩
  have ha : a ≠ 0 := Subtype.coe_ne_coe.mp hne
  have h := ht.aeval (C a * X) ((natDegree_C_mul_X _ ha).trans_ne one_ne_zero)
    (by rwa [leadingCoeff_C_mul_X,mem_nonZeroDivisors_iff_ne_zero])
  rw [map_mul,aeval_C,aeval_X] at h
  exact h

/-- OAI's critical-value lemma works over any coefficient ring carrying
ℚ. Here it is applied over M[other coordinates], with no condition of
algebraic independence on those coefficients themselves. -/
private lemma critical (hij : i ≠ j) (hy : AlgebraicIndependent M y)
    (hv : ∀ k : ℕ, O.valuation ((k : K) + 1) = 1) (hx : ∀ k, k ≠ i → y k ∈ O)
    {d u : K} {m : ℕ} {q : Polynomial (rest M y i)}
    (hq : q.Monic) (hd : 2 ≤ q.natDegree)
    (hn : d * factor (y j) m ≠ 0)
    (he : aeval u q = factor (y j) m * y i)
    (hd' : O.valuation (d * factor (y j) m) = O.valuation (aeval u q.derivative))
    (hs : O.valuation (d * factor (y j) m) < 1) :
    ∃ b ∈ menu M q.natDegree y, 1 < O.valuation (d * b) := by
  have hq' : aeval u q.derivative ≠ 0 := by
    rw [← O.valuation.ne_zero_iff,← hd',O.valuation.ne_zero_iff]
    exact hn
  obtain ⟨g,hg,hg₀,hg₁,hv⟩ := Critical.exists_monic_lower_degree hv hq hd hq'
    (hd' ▸ hs)
  have hS : factor (y j) m ∈ rest M y i := by
    have hj : y j ∈ rest M y i := Algebra.subset_adjoin ⟨j,hij.symm,rfl⟩
    exact mul_mem (pow_mem hj _) (pow_mem (sub_mem hj (ofNat_mem _ _)) _)
  have hgn : aeval (factor (y j) m * y i) g ≠ 0 := fun he =>
    scaled_trans hy hS (right_ne_zero_of_mul hn) ⟨_,hg.ne_zero,he⟩
  apply reward (.critical i j hij m g hg hg₀ hg₁)
  rw [he,map_mul,← hd',mul_comm _ (O.valuation (d * _))] at hv
  rw [← mul_assoc,← mul_div_assoc,← mul_assoc,map_mul,map_div₀,map_mul]
  exact ((one_lt_div₀ (O.valuation.pos_iff.mpr hgn)).mpr hv).trans_le
    (le_mul_of_one_le_right' (others_le O i (fun k _ => hy.ne_zero k) hx))

/-- Multiplier for the two possible specializations at infinity. -/
def blend (k : ℕ) (t u v : K) := u + (t ^ k / (t - 2) ^ 2) * (v - u)

omit [CharZero M] in
lemma endpoints (a : Bool) :
    ∃ k : ℕ, ∀ u v : K, Endpoints a (fun t => blend k t u v) u v :=
  MonicStep.endpoints a

omit [Fintype I] [DecidableEq I] [CharZero K] in
private lemma naturals (hM : ∀ c, algebraMap M K c ∈ O) (n : ℕ) :
    O.valuation ((n : K) + 1) = 1 := by
  simpa using unit_constant hM (c := (n : M) + 1) (Nat.cast_add_one_ne_zero n)

private lemma paid (hij : i ≠ j) (k : ℕ) (hy : AlgebraicIndependent M y)
    {d : K} (hd : d ≠ 0) (hM : ∀ a, algebraMap M K a ∈ O)
    (hx : ∀ a, x a ∈ O) (hfix : ∀ a, a ≠ i → y a = x a)
    {p : Polynomial (rest M y i)} (hm : p.Monic) (hn : 2 ≤ p.natDegree)
    (he : y i = blend k (y j) (x i) (aeval (x i) p))
    (he' : d = blend k (y j) 1 (aeval (x i) p.derivative))
    (hnew : O.valuation d ≠ 1 ∨ ∃ a, y a ∉ O) :
    ∃ b ∈ menu M p.natDegree y, 1 < O.valuation (d * b) := by
  have hx' (a : I) (h : a ≠ i) : y a ∈ O := hfix a h ▸ hx _
  have hint := rest_le hM hx'
  let A := y j ^ k
  let B := (y j - 2) ^ 2
  let m := k * (p.natDegree - 1)
  let s := factor (y j) m
  have hy' : y = update x i (blend k (y j) (x i) (aeval (x i) p)) := by
    funext a
    by_cases ha : a = i
    · subst a; rwa [update_self]
    rw [update_of_ne ha,hfix _ ha]
  have hs : s = A ^ (p.natDegree - 1) * B := by simp only [s, factor,m,A,B,pow_mul]
  obtain ⟨ha,hor⟩ : O.valuation A = 1 ∧
      (O.valuation (y j - 2) < 1 ∨ O.valuation (d * s) < 1) := by
    have hn' := hnew
    rw [hy',he'] at hn'
    rw [hs,he']
    exact MonicStep.split i k _ (hx' j hij.symm) hx
      (constant_ring hint p (hx i)) (constant_ring hint _ (hx i))
      (by simpa [one_add_one_eq_two] using naturals hM 1) hn'
  have hA : A ≠ 0 := (O.valuation.ne_zero_iff).mp (ha.trans_ne one_ne_zero)
  have ht : y j - 2 ≠ 0 := by
    exact sub_ne_zero.mpr fun e => hy.transcendental j
      (e.symm ▸ (by simpa [map_ofNat] using isAlgebraic_algebraMap (A := K) (2 : M)))
  have hB : B ≠ 0 := pow_ne_zero _ ht
  have hj : y j ∈ rest M y i := Algebra.subset_adjoin ⟨j,hij.symm,rfl⟩
  let a : rest M y i := ⟨A,pow_mem hj _⟩
  let b : rest M y i := ⟨B,pow_mem (sub_mem hj (ofNat_mem _ _)) _⟩
  let z := A * x i
  obtain ⟨q,hq,hqd,hq₁,hq₂⟩ := MonicStep.normal_form hm hn a b
    (Subtype.coe_ne_coe.mp hA) hB (x i)
  have hv : aeval z q = s * y i := by rw [hs,he]; exact hq₁
  have hv' : A * aeval z q.derivative = s * d := by rw [hs,he']; exact hq₂
  by_cases hsm : O.valuation (d * s) < 1
  · rw [← hqd]
    refine critical hij hy (naturals hM) hx' hq (by omega) (m := m) ?_ hv ?_ hsm
    · exact mul_ne_zero hd (show s ≠ 0 by rw [hs]; exact mul_ne_zero (pow_ne_zero _ hA) hB)
    · change O.valuation (d * s) = _
      rw [mul_comm,← hv',map_mul,ha,one_mul]
  have hv₀ : aeval z q ∈ O := constant_ring hint q (mul_mem (pow_mem (hx' _ hij.symm) _) (hx i))
  have hcomp : O.valuation (y i) ≤ O.valuation d := by
    rw [hv,← O.valuation_le_one_iff,map_mul] at hv₀
    have h₀ : 0 < O.valuation s := O.valuation.pos_iff.mpr (by
      rw [hs]; exact mul_ne_zero (pow_ne_zero _ hA) hB)
    apply le_of_mul_le_mul_left _ h₀
    exact hv₀.trans (by rw [← map_mul,mul_comm]; exact not_lt.mp hsm)
  apply gain hij 0 hy (fun i hi _ => by simpa [shifted] using hx' i hi)
    (by simpa [shifted] using hcomp) (X - C 2)
  · simpa [map_ofNat] using ht
  · simpa [map_ofNat] using hor.resolve_right hsm

omit [CharZero M] [Fintype I] in
private lemma part_blend (hx : IsTranscendenceBasis M x) (hij : i ≠ j)
    (k : ℕ) (z : K) :
    part hx i (blend k (x j) (x i) z) = blend k (x j) 1 (part hx i z) := by
  have h (q : K) (hq : q ∈ rest M x i) := part_rest hx i hq
  have hj : x j ∈ rest M x i := Algebra.subset_adjoin ⟨j,hij.symm,rfl⟩
  have ha := h _ (pow_mem hj k)
  have hb := h _ (pow_mem (sub_mem hj (ofNat_mem _ 2)) 2)
  simp only [blend,map_add,Derivation.leibniz,Derivation.leibniz_div,map_sub,ha,hb,
    part_y,ite_true,mul_zero,sub_zero,add_zero,smul_eq_mul]

omit [CharZero M] [Fintype I] [DecidableEq I] in
/-- The multiplier and critical polynomial are nonzero at the generic
point. The normalization also serves to prove this before testing
individual primes. -/
private lemma monic_ne (hx : AlgebraicIndependent M x) (hij : i ≠ j)
    {p : Polynomial (rest M x i)} (hp : p.Monic) (hn : 2 ≤ p.natDegree) (k : ℕ) :
    blend k (x j) 1 (aeval (x i) p.derivative) ≠ 0 := by
  have hB : (x j - 2) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr fun he =>
    hx.transcendental j (he.symm ▸
      (by simpa [map_ofNat] using isAlgebraic_algebraMap (A := K) (2 : M))))
  have hj : x j ∈ rest M x i := Algebra.subset_adjoin ⟨j,hij.symm,rfl⟩
  let a : rest M x i := ⟨x j ^ k,pow_mem hj _⟩
  let b : rest M x i := ⟨(x j - 2) ^ 2,pow_mem (sub_mem hj (ofNat_mem _ _)) _⟩
  have ha : x j ^ k ≠ 0 := pow_ne_zero _ (hx.ne_zero _)
  obtain ⟨q,_,hq,_,hd⟩ := MonicStep.normal_form hp hn a b (Subtype.coe_ne_coe.mp ha) hB (x i)
  have hd₀ : aeval (x j ^ k * x i) q.derivative ≠ 0 := fun he =>
    scaled_trans hx a.property ha ⟨_,derivative_ne_zero.mpr (by omega),he⟩
  exact right_ne_zero_of_mul (hd.symm.trans_ne (mul_ne_zero ha hd₀))

/-- Monic interpolation over M, with the parameter occupying slot j.
The input is already extended by the parameter. -/
theorem monic (hx : IsTranscendenceBasis M x) (hij : i ≠ j) (k : ℕ)
    (p : K[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hc : ∀ n, p.coeff n ∈ rest M x i) :
    Valid hx (update x i (blend k (x j) (x i) (p.eval (x i))))
      (blend k (x j) 1 (p.derivative.eval (x i))) p.natDegree := by
  let y := update x i (blend k (x j) (x i) (p.eval (x i)))
  let d := blend k (x j) 1 (p.derivative.eval (x i))
  have hf (a) (h : a ≠ i) : y a = x a := update_of_ne h ..
  have he : ordinary hx y = d ∧ d ≠ 0 := by
    obtain ⟨q,rfl⟩ : ∃ q : Polynomial (rest M x i), q.map (algebraMap _ K) = p :=
      (mem_map_range (algebraMap (rest M x i) K)).mpr fun n => ⟨⟨_,hc n⟩,rfl⟩
    have hq := monic_of_injective (f := algebraMap (rest M x i) K) Subtype.val_injective hp
    rw [hq.natDegree_map] at hn
    dsimp only [y,d]
    rw [derivative_map,eval_map_algebraMap,eval_map_algebraMap]
    refine ⟨?_,monic_ne hx.1 hij hq hn k⟩
    rw [ordinary_update,part_blend hx hij,chain,part_y,ite_eq_left rfl,mul_one]
  refine ⟨he.1,he.2,?_⟩
  have hy : AlgebraicIndependent M y := ((basis_iff hx).mpr (he.1.trans_ne he.2)).1
  have hr : rest M y i = rest M x i :=
    congrArg (Algebra.adjoin M) (Set.image_congr fun _ h => hf _ h)
  obtain ⟨q,eq⟩ : ∃ q : Polynomial (rest M y i), q.map (algebraMap _ K) = p :=
    (mem_map_range (algebraMap (rest M y i) K)).mpr fun n =>
      ⟨⟨_,by rw [hr]; exact hc n⟩,rfl⟩
  have hq := monic_of_injective (f := algebraMap (rest M y i) K)
    Subtype.val_injective (eq.symm ▸ hp)
  have hqn : q.natDegree = p.natDegree := (hq.natDegree_map (algebraMap _ K)).symm.trans (congrArg natDegree eq)
  change Pays M x y d (menu M p.natDegree y)
  rw [← hqn]
  intro O hM ht hbad
  refine paid hij k hy he.2 hM ht hf hq (hqn.symm ▸ hn) ?_ ?_ hbad
  · rw [hf j hij.symm,← eval_map_algebraMap,eq]
    exact update_self ..
  · rw [hf j hij.symm,← eval_map_algebraMap,← derivative_map,eq]

end Monic

section Similarity

def homothety (e c : M) (u : K) :=
  algebraMap M K e + algebraMap M K c * (u - algebraMap M K e)

omit [CharZero M] [CharZero K] in
/-- The numerator at 1 is c. This also treats a repeated root of the
multiplier without making any separability assumption about it. -/
private lemma numerator (t : K) (k : ℕ) {c : M} (hc : c ≠ 0)
    (ht : Transcendental M t) :
    ∃ q : M[X], aeval t q ≠ 0 ∧
      aeval t q = blend k t 1 (algebraMap M K c) * (t - 2) ^ 2 := by
  let q := (X - C 2) ^ 2 + X ^ k * C (c - 1)
  have hq : q ≠ 0 := by
    intro e
    have h : q.eval 1 = c := by
      simp only [q,eval_add,eval_mul,eval_pow,eval_sub,eval_C,eval_X,one_pow,one_mul]
      ring
    rw [e,eval_zero] at h
    exact hc h.symm
  have he : (t - 2) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr fun e =>
    ht (e.symm ▸ (by simpa [map_ofNat] using isAlgebraic_algebraMap (A := K) (2 : M))))
  refine ⟨q,fun e => ht ⟨q,hq,e⟩,?_⟩
  simp only [q,map_add,map_pow,map_sub,map_mul,aeval_X,aeval_C,map_ofNat,map_one,blend]
  rw [add_mul,one_mul,mul_right_comm (t ^ k / _),div_mul_cancel₀ _ he]

/-- Interpolation of a homothety with arbitrary moving centre and
nonzero ratio in M. No algebraic independence on the coefficients. -/
theorem similarity (hx : IsTranscendenceBasis M x) (hij : i ≠ j) (k : ℕ)
    (e c : M) (hc : c ≠ 0) :
    Valid hx (update x i (blend k (x j) (x i) (homothety e c (x i))))
      (blend k (x j) 1 (algebraMap M K c)) 1 := by
  let y := update x i (blend k (x j) (x i) (homothety e c (x i)))
  let d := blend k (x j) 1 (algebraMap M K c)
  obtain ⟨q,hq,he⟩ := numerator (x j) k hc (hx.1.transcendental j)
  have hd : d ≠ 0 := left_ne_zero_of_mul (he.symm.trans_ne hq)
  have hdet : ordinary hx y = d := by
    dsimp only [y,d]
    rw [ordinary_update,part_blend hx hij]
    simp [homothety, Derivation.leibniz,part_y]
  have hy : AlgebraicIndependent M y := ((basis_iff hx).mpr (hdet.trans_ne hd)).1
  refine ⟨hdet,hd,?_⟩
  intro O hM hX hnew
  have hr : homothety e c (x i) ∈ O :=
    add_mem (hM _) (mul_mem (hM _) (sub_mem (hX _) (hM _)))
  have hh := (MonicStep.split i k 0 (hX j) hX hr (hM c)
    (by simpa [one_add_one_eq_two] using naturals hM 1) hnew).2
  have hs : ∃ P : M[X], aeval (x j) P ≠ 0 ∧ O.valuation (aeval (x j) P) < 1 := by
    rcases hh with h|h
    · refine ⟨X - C 2,?_,by simpa [map_ofNat] using h⟩
      simp only [map_sub,aeval_X,map_ofNat]
      exact sub_ne_zero.mpr fun e => hx.1.transcendental j (e.symm ▸
        (by simpa [map_ofNat] using isAlgebraic_algebraMap (A := K) (2 : M)))
    · exact ⟨q,hq,by rw [he]; simp only [pow_zero,one_mul] at h; exact h⟩
  obtain ⟨P,hP,hv⟩ := hs
  obtain ⟨r,hr₀,hr'⟩ := parameter hM (hx.1.transcendental j) P hP hv
  apply gain hij (fun _ => e) hy _ _ r
  · simpa only [y, update_of_ne hij.symm] using hr₀
  · simpa only [y, update_of_ne hij.symm] using hr'
  · intro a ha _
    simp only [shifted,y,update_of_ne ha]
    exact sub_mem (hX a) (hM e)
  · have he : shifted y (fun _ => e) i = d * (x i - algebraMap M K e) := by
      simp only [y,shifted,update_self,blend,homothety,d]
      ring
    rw [he,map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (sub_mem (hX _) (hM _)))

end Similarity

namespace Change

omit [CharZero M] in
/-- A change involving several coordinates. The parameter and the
pivot can be placed first. In the determinant expansion the parameter
row forces its own column, then the pivot row forces its own column. -/
private lemma triangular (hx : IsTranscendenceBasis M x) (i j : I) (hij : i ≠ j)
    (y : I → K) (ht : y j = x j)
    (hp : ∀ a b, a ≠ b → a ≠ i → a ≠ j → part hx a (y b) = 0) :
    ordinary hx y = ∏ a, part hx a (y a) := by
  let A : Matrix I I K := Matrix.of fun a b => part hx a (y b)
  change A.det = ∏ i, A i i
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp
  · intro σ _ hσ
    suffices (∏ a, A (σ a) a) = 0 by rw [this,smul_zero]
    by_contra hn
    have he (a) := Finset.prod_ne_zero_iff.mp hn a (Finset.mem_univ _)
    have hj : σ j = j := by
      by_contra h
      apply he j
      change part hx (σ j) (y j) = 0
      rw [ht,part_y,ite_eq_right (Ne.symm h)]
    have hi : σ i = i := by
      by_contra h
      exact he i (hp _ _ h h ((σ.injective.ne hij).trans_eq hj))
    apply hσ
    ext a
    by_cases h : a = i
    · subst a; exact hi
    by_cases h' : a = j
    · subst a; exact hj
    exact of_not_not fun hn =>
      he a (hp _ _ hn ((σ.injective.ne h).trans_eq hi) ((σ.injective.ne h').trans_eq hj))
  · simp

open ElementaryInterpolation

/-- A split rational multiplier with values 1, −1 at 0, 1 and a
prescribed repetition at infinity. -/
def multiplier (a : Bool) (t : K) :=
  if a then -((t - (3 : ℚ)) / (t - (-1 : ℚ)) * ((t - (1/2 : ℚ)) / (t - (3/2 : ℚ))))
  else (t - (-2 : ℚ)) / (t - (2 : ℚ)) * ((t - (1/2 : ℚ)) / (t - (-1/2 : ℚ)))

omit [CharZero K] in
private lemma mult_eq (a : Bool) (t : K) : multiplier a t = mult a t := by
  cases a <;> rfl

theorem endpoints (a : Bool) : Endpoints (K := K) a (multiplier a) 1 (-1) := by
  rw [show multiplier (K := K) a = mult a from funext (mult_eq a)]
  exact endpoints_mult a

def denominator (B u : K) := 1 + (1/2 : ℚ) * (1 - B) * (u - (1 : ℚ))

def chart (x : I → K) (i : I) (s : Finset I) (B : K) (a : I) :=
  let L := denominator B (x i)
  if a = i then (1 : ℚ) + B * (x a - (1 : ℚ)) / L
  else (if a ∈ s then L⁻¹ else 1) * x a

def jacobian (u : K) (s : Finset I) (B : K) :=
  let L := denominator B u
  B / L ^ 2 * (L⁻¹) ^ s.card

omit [CharZero K] [Fintype I] in
private lemma chart_eq (x : I → K) (i : I) (s : Finset I) (B : K) :
    chart x i s B = point x i s 1 B (den 1 (1 / 2) (x i) B) := by
  funext a
  by_cases ha : a = i <;> simp only [chart,point,ha,denominator,den,scale]
  all_goals rfl

open OAI.NumberTheory.Vojta.Unbounded.Switch renaming extend → tuple

omit [CharZero M] [CharZero K] in
private lemma rational (δ : Derivation M K K) (c : ℚ) : δ c = 0 := by
  rw [← map_ratCast (algebraMap M K), Derivation.map_algebraMap]

omit [Fintype I] [DecidableEq I] [CharZero M] [CharZero K] in
private lemma dmult (δ : Derivation M K K) {t : K} (ht : δ t = 0) (a : Bool) :
    δ (multiplier a t) = 0 := by
  cases a <;> simp only [multiplier,ite_true,Bool.false_eq_true,ite_false,map_neg,
    Derivation.leibniz,Derivation.leibniz_div,map_sub,rational,ht,sub_zero,smul_zero,
    add_zero, neg_zero]

omit [Fintype I] [DecidableEq I] [CharZero M] in
private lemma dden (δ : Derivation M K K) (u B : K) (hb : δ B = 0) :
    δ (denominator B u) = (1 / 2 : ℚ) * (1 - B) * δ u := by
  unfold denominator
  rw [map_add,Derivation.map_one_eq_zero,zero_add,Derivation.leibniz,Derivation.leibniz,
    map_sub,map_sub,Derivation.map_one_eq_zero,hb,rational,rational]
  simp

omit [Fintype I] [DecidableEq I] [CharZero M] in
private lemma pivot (δ : Derivation M K K) (u B : K) (hu : δ u = 1) (hb : δ B = 0) :
    δ (((1 : ℚ) : K) + B * (u - (1 : ℚ)) / denominator B u) = B / denominator B u ^ 2 := by
  rw [map_add,rational,Derivation.leibniz_div,dden δ u B hb,Derivation.leibniz,
    map_sub,hu,rational,hb]
  simp only [smul_eq_mul, zero_add,sub_zero,mul_zero,add_zero,mul_one]
  rw [div_eq_mul_inv (B : K),inv_pow]
  simp only [denominator]
  ring

variable {t : K} (hx : IsTranscendenceBasis M (tuple x t))

omit [Fintype I] [CharZero M] in
private lemma derivatives (a : Bool) (k l : I) :
    let δ := part hx (some k)
    δ (multiplier a t) = 0 ∧ δ (x l) = if l = k then 1 else 0 := by
  have ht : part hx (some k) t = 0 := by
    simpa using part_y hx (some k) none
  exact ⟨dmult _ ht a,by simpa using part_y hx (some k) (some l)⟩

include hx in
omit [Fintype I] in
private lemma nonzero (a : Bool) (i : I) :
    multiplier a t ≠ 0 ∧ denominator (multiplier a t) (x i) ≠ 0 := by
  have hv (q : ℚ) : t - q ≠ 0 :=
    sub_ne_zero.mpr (ne_rat (hx.1.restrictScalars (algebraMap ℚ M).injective) none q)
  constructor
  · cases a
    · exact mul_ne_zero (div_ne_zero (hv _) (hv _)) (div_ne_zero (hv _) (hv _))
    · exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (hv _) (hv _)) (div_ne_zero (hv _) (hv _)))
  intro he
  have H := congrArg (part hx (some i)) he
  obtain ⟨hb,hi⟩ := derivatives hx a i i
  rw [dden _ _ _ hb, map_zero,hi,ite_eq_left rfl,mul_one] at H
  rw [denominator,H,zero_mul,add_zero] at he
  exact one_ne_zero he

omit [Fintype I] [CharZero M] in
private lemma off (a : Bool) (s : Finset I) (k l : I) (hk : k ≠ i) :
    part hx (some k) (chart x i s (multiplier a t) l) =
      (if l ∈ s then (denominator (multiplier a t) (x i))⁻¹ else 1) *
      (if l = k then 1 else 0) := by
  obtain ⟨hb,hi⟩ := derivatives hx a k i
  have hd := dden (part hx (some k)) (x i) _ hb
  rw [hi,ite_eq_right hk.symm,mul_zero] at hd
  unfold chart
  have hl := (derivatives hx a k l).2
  by_cases he : l = i
  · subst l
    rw [ite_eq_left rfl,ite_eq_right hk.symm,mul_zero]
    simp only [map_add,rational,Derivation.leibniz_div,Derivation.leibniz,hb,hd,
      map_sub,hi,ite_eq_right hk.symm,smul_zero,sub_zero,add_zero]
  rw [ite_eq_right he]
  by_cases hs : l ∈ s
  · rw [ite_eq_left hs,Derivation.leibniz,hl,Derivation.leibniz_inv,hd,
      smul_zero,smul_zero,add_zero,smul_eq_mul]
  rw [ite_eq_right hs,one_mul,one_mul]
  exact hl

omit [CharZero M] in
private lemma det_formula (a : Bool) (s : Finset I) (hi : i ∉ s) :
    ordinary hx (tuple (chart x i s (multiplier a t)) t) =
      jacobian (x i) s (multiplier a t) := by
  rw [triangular hx (some i) none (by simp) (tuple (chart x i s (multiplier a t)) t) rfl ?_]
  · rw [Fintype.prod_option, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have ht : part hx none t = 1 := by simpa using part_y hx none none
    have hp : part hx (some i) (chart x i s (multiplier a t) i) =
        multiplier a t / denominator (multiplier a t) (x i) ^ 2 := by
      unfold chart
      rw [ite_eq_left rfl]
      exact pivot _ _ _ (by simpa using (derivatives hx a i i).2) (derivatives hx a i i).1
    simp only [tuple, Option.elim_none, Option.elim_some,ht,hp,one_mul]
    refine congrArg (fun z : K => multiplier a t / denominator (multiplier a t) (x i) ^ 2 * z) ?_
    let r := (denominator (multiplier a t) (x i))⁻¹
    refine Eq.trans ?_ (show (∏ k ∈ Finset.univ.erase i, if k ∈ s then r else 1) = r ^ s.card by
      rw [Finset.prod_ite_mem _ _ (fun _ => r),Finset.inter_eq_right.mpr ?_,Finset.prod_const]
      exact fun k hk => Finset.mem_erase.mpr
        ⟨fun h => hi (h ▸ hk),Finset.mem_univ _⟩)
    apply Finset.prod_congr rfl
    intro k hk
    rw [off hx a s k k (Finset.mem_erase.mp hk).1,ite_eq_left rfl,mul_one]
  · rintro (_|k) (_|l) h h' h'' <;> try contradiction
    · exact (part_y hx (some k) none).trans (ite_eq_right (by simp))
    · exact (off hx a s k l (mt (congrArg some) h')).trans (by
        rw [ite_eq_right (mt (congrArg some) h.symm),mul_zero])

/-- Affine chart change on an arbitrary finite subset of coordinates.
The separated rational helpers produced by OAI remain separated over M. -/
theorem valid (a : Bool) (s : Finset I) (hi : i ∉ s) :
    Valid hx (tuple (chart x i s (multiplier a t)) t)
      (jacobian (x i) s (multiplier a t)) 1 := by
  obtain ⟨hb,hl⟩ := nonzero hx a i
  have hd : jacobian (x i) s (multiplier a t) ≠ 0 :=
    mul_ne_zero (div_ne_zero hb (pow_ne_zero _ hl)) (pow_ne_zero _ (inv_ne_zero hl))
  have he := det_formula hx a s hi
  refine ⟨he,hd,?_⟩
  have hy := ((basis_iff hx).mpr (he.trans_ne hd)).1.restrictScalars (algebraMap ℚ M).injective
  rw [chart_eq] at hy ⊢
  intro O hM ht hn
  have hr (q : ℚ) : algebraMap ℚ K q ∈ O := by
    rw [IsScalarTower.algebraMap_apply ℚ M K]
    exact hM _
  obtain ⟨j,hj,hg⟩ := ElementaryInterpolation.pays x i s hi 1 (1/2) a t (multiplier a t)
    _ (mult_eq a t) rfl hy hd O hr (fun k => ht (some k)) (ht none) hn
  have hj' : j ≠ 0 := by
    intro e
    rw [e,mul_zero,map_zero] at hg
    exact one_pos.not_gt hg
  exact ⟨j,rational_helper _ none hj hj',hg⟩

omit [Fintype I] in
/-- The multiplier endpoint −1 recovers the desired chart, with
its usual sign. -/
lemma at_minus (h : x i ≠ 0) (s : Finset I) :
    chart x i s (-1) i = (x i)⁻¹ ∧
    (∀ a, a ≠ i → chart x i s (-1) a = if a ∈ s then x a / x i else x a) ∧
    jacobian (x i) s (-1) = -1 / (x i) ^ (2 + s.card) := by
  have hd : denominator (-1) (x i) = x i := by
    norm_num [denominator]
  simp only [chart,jacobian,hd,ite_true,Rat.cast_one]
  refine ⟨by field_simp; ring,fun a ha => ?_,by rw [inv_pow,pow_add,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_assoc]⟩
  rw [ite_eq_right ha]
  split <;> simp [div_eq_mul_inv,mul_comm]

end Change

end VojtaGVF.Bonus
