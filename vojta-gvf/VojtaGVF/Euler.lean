module

public import VojtaGVF.LogRelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Descent

section Euler
open Filter Topology Module KaehlerDifferential
open Adelic MovingLine Cotangent

variable {ι M E I J : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [DecidableEq I]
  (B : Basis I M Ω[M⁄ℚ]) (ψ : M →+* Global.L (Rational ι) hh)

open OAI.NumberTheory.Transcendence.Fields
variable {s : Finset M}

variable (φ : E →+* Ultrafield u F)
local notation "θ" => algebraMap M E
local notation "U" => Ultrafield.mk (u := u) (F := F)

def input (j : Index B s) (i : I) : ι → ℚ := (ψ (elements B j i)).val.rep

def theta (n : ι) (j : Index B s) (y : E) (w : FinPlace (F n)) : F n :=
  ∑ i, R B φ n j y i * (order (prime w).place (input hh B ψ j i n) : F n)

variable {K : Type} [Field K] [NumberField K]

lemma theta_integral (n : ι) (j : Index B s) (y : E) (w : FinPlace (F n))
    (h : ∀ i, w.abv (R B φ n j y i) ≤ 1) :
    w.abv (theta hh B ψ φ n j y w) ≤ 1 := by
  apply sum_le w _ zero_le_one
  intro i
  rw [map_mul]
  refine (mul_le_of_le_one_right (w.abv.nonneg _) ?_).trans (h i)
  exact w.isNonarchimedean.apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _)

variable {ψ φ} {r : ℕ} (h : Over hh ψ φ) (hd : ∀ n, finrank ℚ (F n) ≤ r)

include h hd in
/-- The transported Euler vector *modulo p*, before reduction to
the residue field. The nilpotent part is retained in ramified fields. -/
lemma reduction (j : Index B s) {y : E} {Y : ∀ n, F n} (hy : U Y = φ y) :
    ∃ c : ℝ, ∀ᶠ n in u, ∀ w : FinPlace (F n), c < (w.resPrime.val : ℝ) →
      (∀ i, w.abv (R B φ n j y i) ≤ 1) →
        w.abv (theta hh B ψ φ n j y w - Tame.value w (Y n)) ≤ w.abv w.resPrime.val := by
  obtain ⟨c,hc⟩ := uniform_relation hd
    (fun i => Ultrafield.mk_rep (φ (row B j y i)))
    (fun i => cast hh h (elements B j i)) hy (row_eq B j y)
  refine ⟨max c r,?_⟩
  filter_upwards [hc] with n hn w hp hi
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
  have he := (e_le_degree w).trans_lt ((hd n).trans_lt
    (show r < w.resPrime.val from by exact_mod_cast h₂))
  exact Tame.adjust w hi (hn w h₁ hi)
    (fun i => Tame.rat_value w he (input hh B ψ j i n))
    (by rw [sub_self,map_zero]; exact w.abv.nonneg _)

include h hd in
theorem uniform_reduction {A : Type} [Fintype A] {Y : A → E} {Z : A → ∀ n, F n}
    (hy : ∀ a, U (Z a) = φ (Y a)) (s : Finset M) :
    ∃ c : ℝ, ∀ᶠ n in u, ∀ (w : FinPlace (F n)), c < (w.resPrime.val : ℝ) →
      ∀ (j : Index B s) (a : A), (∀ i, w.abv (R B φ n j (Y a) i) ≤ 1) →
        w.abv (theta hh B ψ φ n j (Y a) w - Tame.value w (Z a n)) ≤ w.abv w.resPrime.val := by
  choose c hc using fun p : Index B s × A => reduction hh B h hd p.1 (hy p.2)
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d,(eventually_all.mpr hc).mono fun n hn w hw j a =>
    hn (j,a) w ((hd (Set.mem_range_self _)).trans_lt hw)⟩

end Euler

section Push
open Filter Topology Module KaehlerDifferential
open Adelic MovingLine Cotangent

variable {ι M E I J : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [DecidableEq I]
  (B : Basis I M Ω[M⁄ℚ]) (ψ : M →+* Global.L (Rational ι) hh)

open OAI.NumberTheory.Transcendence.Fields
variable {s : Finset M}

variable (φ : E →+* Ultrafield u F)
local notation "θ" => algebraMap M E
local notation "U" => Ultrafield.mk (u := u) (F := F)

def forward (n : ι) (j : Index B s) : Matrix I I ℚ :=
  Matrix.of fun i k => (ψ ((frame B j).toMatrix B i k)).val.rep n

local notation "P" => forward hh B ψ (s := s)
local notation "C" => back hh B (fun j : Index B s => frame B j) ψ

lemma forward_rep : Represents hh B (fun j : Index B s => frame B j) ψ P :=
  fun _ _ _ => Ultrafield.mk_rep _

def pair {K : Type} [Field K] [CharZero K] (a : I → K) (b : I → ℚ) :=
  a ⬝ᵥ (algebraMap ℚ K ∘ b)

variable (h : Over hh ψ φ)
omit [Algebra.IsAlgebraic M E] in
include h in
private lemma trans_rep (j l : Index B s) (i k : I) :
    U (fun n => algebraMap ℚ (F n) ((P n j * C n l) i k)) =
      φ (θ (((frame B j).toMatrix B * B.toMatrix (frame B l)) i k)) := by
  simp only [Matrix.mul_apply,map_sum,map_mul]
  rw [mk_sum (fun n t => algebraMap ℚ (F n) (P n j i t) * algebraMap ℚ (F n) (C n l t k))]
  apply Finset.sum_congr rfl
  intro t _
  change U ((fun n => algebraMap ℚ (F n) (P n j i t)) *
    (fun n => algebraMap ℚ (F n) (C n l t k))) = _
  rw [map_mul]
  exact congrArg₂ (· * ·) (cast hh h _) (cast hh h _)

include h in
private lemma change_at (j l : Index B s) (y : E) :
    ∀ᶠ n in u, ((P n j * C n l).map (algebraMap ℚ (F n))) *ᵥ R B φ n l y = R B φ n j y := by
  have he (i) : ∀ᶠ n in u, ∑ k, algebraMap ℚ (F n) ((P n j * C n l) i k) *
      R B φ n l y k = R B φ n j y i := by
    let a := fun n k => algebraMap ℚ (F n) ((P n j * C n l) i k) * R B φ n l y k
    refine (Ultrafield.mk_eq_mk (u := u) (x := fun n => ∑ k, a n k)
      (y := (φ (row B j y i)).rep)).mp ?_
    rw [mk_sum a,Ultrafield.mk_rep,← row_change B j l y,Matrix.mulVec_apply,dotProduct,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change U ((fun n => algebraMap ℚ (F n) ((P n j * C n l) i k)) *
      (φ (row B l y k)).rep) = _
    rw [map_mul,trans_rep hh B ψ φ h j l i k,Ultrafield.mk_rep,map_mul]
    rfl
  exact (eventually_all.mpr he).mono fun n hn => funext hn

include h in
/-- Evaluate the same vector in every chart. This is an exact identity
at the finite stages, before taking norms or reducing. -/
theorem push (j l : Index B s) (y : E) :
    ∀ᶠ n in u, ∀ b : I → ℚ, pair (R B φ n j y) b =
      pair (R B φ n l y) ((P n j * C n l)ᵀ *ᵥ b) := by
  filter_upwards [change_at hh B ψ φ h j l y] with n hn b
  let f := algebraMap ℚ (F n)
  have e : f ∘ ((P n j * C n l)ᵀ *ᵥ b) =
      ((P n j * C n l).map f)ᵀ *ᵥ (f ∘ b) := funext fun i => f.map_mulVec _ _ i
  rw [pair,pair,e,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,hn]

end Push

section PairBounds
open Filter Topology Module
variable {I K : Type} [Fintype I] [Field K] [NumberField K]
  {C T : ℝ} {a : I → K} {x : I → ℚ} (w : FinPlace K)

/-- A single multiplier, independent of the stage and the number field. -/
def clear (S : ℕ) := S.factorial ^ (S+1)

lemma clear_ne (S : ℕ) : clear S ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)

lemma nat_le (d : ℕ) : w.abv d ≤ 1 :=
  w.isNonarchimedean.apply_natCast_le_one (map_zero_le _ _) (map_one _)

lemma clear_le {S : ℕ} (hs : w.resPrime.val ≤ S) (hc : C ≤ S) :
    w.abv (clear S : K) * C ≤ w.abv w.resPrime.val := by
  have hfac : w.abv (S.factorial : K) ≤ w.abv w.resPrime.val := by
    obtain ⟨m,he⟩ := Nat.dvd_factorial w.resPrime.property.pos hs
    rw [he,Nat.cast_mul,map_mul]
    exact mul_le_of_le_one_right (w.abv.nonneg _) (nat_le w _)
  have h : C ≤ (w.resPrime.val : ℝ) ^ S := by
    apply hc.trans
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w.resPrime.property.two_le S)
  rw [clear,Nat.cast_pow,map_pow]
  refine (mul_le_mul_of_nonneg (pow_le_pow_left₀ (w.abv.nonneg _) hfac _) h (pow_nonneg (w.abv.nonneg _) _)
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  · rw [pow_succ',mul_assoc,← mul_pow,w.abv_resPrime,inv_mul_cancel₀
      (by exact_mod_cast w.resPrime.property.ne_zero),one_pow,mul_one]

lemma pair_arch (w : NumberField.InfinitePlace K) (ha : ∀ i, w (a i) ≤ C)
    (hx : ∀ i, |(x i : ℝ)| ≤ T) (ht : 0 ≤ T) :
    w (pair a x) ≤ Fintype.card I * (C * T) := by
  rw [← nsmul_eq_mul,← Finset.card_univ]
  refine (w.val.sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
  rw [map_mul]
  refine mul_le_mul_of_nonneg (ha i) ?_ (w.val.nonneg _) ht
  change w (x i : K) ≤ T
  rw [w.map_ratCast,← Rat.norm_cast_real,Real.norm_eq_abs]
  exact hx _

lemma coord_mul (x : ℚ) (n : ℤ) :
    w.abv (w.resPrime.val * algebraMap ℚ K x - (n : K)) =
      (prime w).abv ((prime w).resPrime.val * x - (n : ℚ)) := by
  rw [prime_eq,prime,FinPlace.abv_comap,map_sub (algebraMap ℚ K),map_mul (algebraMap ℚ K),
    map_natCast (algebraMap ℚ K),map_intCast (algebraMap ℚ K)]

lemma pair_bound (ha : ∀ i, w.abv (a i) ≤ C) (hc : 0 ≤ C)
    (hx : ∀ i, (prime w).abv ((prime w).resPrime.val * x i) ≤ 1) :
    w.abv (w.resPrime.val * pair a x) ≤ C := by
  rw [pair,dotProduct,Finset.mul_sum]
  refine sum_le w _ hc fun i => ?_
  rw [mul_left_comm,map_mul]
  refine (mul_le_of_le_one_right (w.abv.nonneg _) ?_).trans (ha i)
  have h := hx i
  rwa [prime_eq,prime,FinPlace.abv_comap,map_mul,map_natCast] at h

lemma pair_mod (ha : ∀ i, w.abv (a i) ≤ 1) (d : I → ℤ) (c : ℤ)
    (hx : ∀ i, (prime w).abv ((prime w).resPrime.val * x i - c * (d i : ℚ)) ≤
      ((prime w).resPrime.val : ℝ)⁻¹) :
    w.abv (w.resPrime.val * pair a x - c * (∑ i, a i * (d i : K))) ≤ w.abv w.resPrime.val := by
  rw [pair,dotProduct,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_le w _ (w.abv.nonneg _) fun i => ?_
  rw [mul_left_comm,mul_left_comm (c : K),← mul_sub,map_mul]
  refine (mul_le_of_le_one_left (w.abv.nonneg _) (ha i)).trans ?_
  rw [Function.comp_apply,← Int.cast_mul,coord_mul,w.abv_resPrime,Int.cast_mul]
  simpa only [prime_eq] using hx i

lemma clear_integral {S : ℕ} (hs : w.resPrime.val ≤ S) (hc : C ≤ S)
    {y : K} (hy : w.abv (w.resPrime.val * y) ≤ C) :
    w.abv ((clear S : K) * y) ≤ 1 := by
  have hp := w.abv.pos (Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero)
  rw [← mul_le_mul_iff_right₀ hp, mul_one, ← map_mul, mul_left_comm,map_mul]
  exact (mul_le_mul_of_nonneg_left hy (w.abv.nonneg _)).trans (clear_le w hs hc)

end PairBounds

section Admissible
open Filter Topology Module
open Adelic MovingLine

variable {I K A : Type} [Field K] [NumberField K]

/-- One scalar per vector and *rational* prime. The second inequality
is modulo the ideal (p), also when e > 1. -/
def Congruences (S : ℕ) (V : I → A → K) (t : FinPlace K → A → K) : Prop :=
  ∃ c : I → FinPlace ℚ → ℤ, ∀ w : FinPlace K, S < w.resPrime.val → ∀ i a,
    w.abv (w.resPrime.val * V i a) ≤ 1 ∧
    w.abv (w.resPrime.val * V i a - c i (prime w) * t w a) ≤ (w.resPrime.val : ℝ)⁻¹

/-- A simultaneous short family for the intrinsic logarithmic Euler symbol. -/
def Admissible (x : A → K) (S : ℕ) (V : I → A → K) (T : ℝ) : Prop :=
  (∀ w : NumberField.InfinitePlace K, ∀ i a, w (V i a) ≤ Real.exp T) ∧
  (∀ w : FinPlace K, w.resPrime.val ≤ S → ∀ i a, w.abv (V i a) ≤ 1) ∧
  Congruences S V (fun w a => Tame.value w (x a)) ∧
  ∀ w : FinPlace K, S < w.resPrime.val → w.e < w.resPrime.val

lemma Admissible.reindex {x : A → K} {S : ℕ} {V : I → A → K} {T : ℝ}
    (h : Admissible x S V T) {D : Type} (e : D → I) :
    Admissible x S (V ∘ e) T := by
  obtain ⟨ha,hb,⟨c,hc⟩,ht⟩ := h
  exact ⟨fun w i => ha w (e i),fun w hw i => hb w hw (e i),
    ⟨c ∘ e,fun w hw i => hc w hw (e i)⟩,ht⟩

lemma below_inf (w : NumberField.InfinitePlace K) : below (.inf w) = Short.arch := by
  rw [below,Place.comap_inf,Short.arch,Subsingleton.elim (w.comap _) default]

lemma prime_unique (v w : FinPlace K) (h : v.resPrime = w.resPrime) : prime v = prime w :=
  FinPlace.rat_resPrime_injective (by rw [prime_eq,prime_eq,h])

lemma replace_mod (w : FinPlace K) {z t y : K} {c : ℤ}
    (h : w.abv (z - c * t) ≤ w.abv w.resPrime.val)
    (ht : w.abv (t - y) ≤ w.abv w.resPrime.val) :
    w.abv (z - c * y) ≤ w.abv w.resPrime.val := by
  have hc : w.abv (c : K) ≤ 1 :=
    w.isNonarchimedean.apply_intCast_le_one (map_zero_le _ _) (map_one _) (map_neg_eq_map _)
  have hm : w.abv (c * (t-y)) ≤ w.abv w.resPrime.val := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) hc).trans ht
  have e := (w.isNonarchimedean _ _).trans (max_le h hm)
  rwa [mul_sub,sub_add_sub_cancel] at e

lemma scale_mod (w : FinPlace K) {z t : K} {c : ℤ}
    (h : w.abv (w.resPrime.val * z) ≤ 1)
    (h' : w.abv (w.resPrime.val * z - c * t) ≤ w.abv w.resPrime.val) (d : ℕ) :
    w.abv (w.resPrime.val * ((d : K) * z)) ≤ 1 ∧
    w.abv (w.resPrime.val * ((d : K) * z) - ((d * c : ℤ) : K) * t) ≤ (w.resPrime.val : ℝ)⁻¹ := by
  rw [Int.cast_mul,Int.cast_natCast,mul_left_comm,mul_assoc,← mul_sub,
    map_mul w.abv (d : K),map_mul w.abv (d : K),
    ← w.abv_resPrime]
  exact ⟨(mul_le_of_le_one_left (w.abv.nonneg _) (nat_le w _)).trans h,
    (mul_le_of_le_one_left (w.abv.nonneg _) (nat_le w _)).trans h'⟩

end Admissible

end VojtaGVF.Descent
