module

public import VojtaGVF.MaxFrame
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace VojtaGVF.Tame

section TruncatedPolynomial
open Polynomial
variable {R B : Type} [CommRing R] [CommRing B] (σ : R →+* B) (t : B)

local notation "ev" => eval₂RingHom σ t

private lemma coeff_zero (x : R) : ev (C x) = σ x := eval₂_C ..
private lemma at_X : ev X = t := eval₂_X ..

variable (hs : ∀ x, σ x = 0 ∨ IsUnit (σ x)) (ht : IsNilpotent t)
include hs ht in
/-- Stability of the relations under X d/dX. Coefficients need only
map to zero or to a unit. The induction keeps the nilpotent layers. -/
private theorem stable (P : R[X]) (z : B) (n : ℕ) (hn : z * t^n = 0) (h : z * ev P = 0) :
    z * (t * ev (derivative P)) = 0 := by
  induction n generalizing P z with
  | zero =>
    rw [pow_zero,mul_one] at hn
    rw [hn,zero_mul]
  | succ n ih =>
    have he : ev P = ev P.divX * t + σ (P.coeff 0) := by
      conv_lhs => rw [← P.divX_mul_X_add,map_add,map_mul,at_X,coeff_zero]
    rw [he] at h
    rcases hs (P.coeff 0) with hc | hc
    · rw [hc,add_zero,mul_comm _ t,← mul_assoc] at h
      rw [pow_succ',← mul_assoc] at hn
      have h' := ih P.divX (z*t) hn h
      have e : derivative P = derivative P.divX * X + P.divX := by
        conv_lhs => rw [← P.divX_mul_X_add,map_add,derivative_mul,derivative_C,
          add_zero,derivative_X,mul_one]
      rw [e,map_add,map_mul,at_X,← mul_assoc,mul_add,h,add_zero,mul_comm (ev (derivative _))]
      exact h'
    · have hu := ((Commute.all _ _).isNilpotent_mul_left ht).isUnit_add_right_of_commute hc
        (Commute.all (ev P.divX * t) _)
      have hz := hu.mul_right_cancel (h.trans (zero_mul _).symm)
      rw [hz,zero_mul]

/-- A logarithmic derivation on a truncated polynomial algebra. -/
structure EulerDerivation where
  D : B → B
  apply (P : R[X]) : D (ev P) = t * ev (derivative P)
  add (x y : B) : D (x + y) = D x + D y
  mul (x y : B) : D (x * y) = D x * y + x * D y
  parameter : D t = t
  coeff (a : R) : D (σ a) = 0
  divisible (x : B) : t ∣ D x

include hs ht in
theorem make_derivation (he : Function.Surjective ev) : Nonempty (EulerDerivation σ t) := by
  choose p hp using (show Function.Surjective ev from he)
  let d (x : B) := t * ev (derivative (p x))
  have h (P : R[X]) : d (ev P) = t * ev (derivative P) := by
    obtain ⟨n,hn⟩ := ht
    have h' := stable σ t hs ⟨n,hn⟩ (p (ev P) - P) 1 n (by rwa [one_mul])
      (by rw [map_sub,hp,sub_self,mul_zero])
    rwa [one_mul,map_sub,map_sub,mul_sub,sub_eq_zero] at h'
  refine ⟨d,h,?_,?_,?_,?_,fun x => ⟨_,rfl⟩⟩
  · intro x y
    obtain ⟨P,rfl⟩ := he x
    obtain ⟨Q,rfl⟩ := he y
    rw [← map_add,h,h,h,map_add,map_add,mul_add]
  · intro x y
    obtain ⟨P,rfl⟩ := he x
    obtain ⟨Q,rfl⟩ := he y
    rw [← map_mul,h,h,h,derivative_mul,map_add,map_mul,map_mul]
    ring
  · simpa only [at_X,derivative_X,map_one,mul_one] using h X
  · intro a
    simpa only [coeff_zero,derivative_C,map_zero,mul_zero] using h (C a)

end TruncatedPolynomial

section TameRing
open Filter Topology Module IsLocalRing
open OAI.NumberTheory.Transcendence.Arith
open Descent

variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)

abbrev integers := (w.valuation K).valuationSubring
local notation "R" => integers w
local notation "p" => w.resPrime.val

abbrev ModP := R ⧸ Ideal.span {(p : R)}
local notation "B" => ModP w

def reduce : R →+* B := Ideal.Quotient.mk _

lemma mem (x : K) : x ∈ R ↔ w.abv x ≤ 1 :=
  (Valuation.mem_valuationSubring_iff _ x).trans (w.abv_le_one_iff _).symm

lemma small (x : R) : residue R x = 0 ↔ w.abv x.val < 1 := by
  rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff,← not_le,← not_le]
  have e := w.abv_le_iff 1 x.val
  rw [map_one,map_one] at e
  exact e.not.symm

lemma unit (x : R) : IsUnit x ↔ w.abv x.val = 1 := by
  rw [← residue_ne_zero_iff_isUnit,ne_eq,small,not_lt]
  exact ((mem w _).mp x.property).ge_iff_eq

lemma divides (a b : R) : a ∣ b ↔ w.abv b.val ≤ w.abv a.val := by
  constructor
  · rintro ⟨c,rfl⟩
    rw [MulMemClass.coe_mul,map_mul]
    exact mul_le_of_le_one_right (w.abv.nonneg _) ((mem w _).mp c.property)
  intro h
  by_cases ha : a.val = 0
  · rw [ha,map_zero] at h
    have hb : b.val = 0 := (map_eq_zero w.abv).mp (le_antisymm h (w.abv.nonneg _))
    rw [show b = 0 from Subtype.ext hb]
    exact dvd_zero _
  refine ⟨⟨b.val / a.val,(mem w _).mpr ?_⟩,Subtype.ext ?_⟩
  · rwa [map_div₀, div_le_one (w.abv.pos ha)]
  · exact (mul_div_cancel₀ _ ha).symm

lemma mod_iff (x : R) : reduce w x = 0 ↔ w.abv x.val ≤ w.abv (p : K) := by
  rw [reduce,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,divides]
  rfl

lemma mod_eq (x y : R) : reduce w x = reduce w y ↔ w.abv (x.val - y.val) ≤ w.abv (p : K) := by
  rw [← sub_eq_zero,← map_sub,mod_iff]
  rfl

lemma mod_p : (p : B) = 0 := by
  rw [← map_natCast (reduce w),mod_iff]
  exact le_rfl

instance nontrivial : Nontrivial B := by
  refine ⟨1,0,?_⟩
  rw [← map_one (reduce w),ne_eq,mod_iff]
  exact not_le.mpr (by change w.abv (p : K) < w.abv 1; rw [map_one]; exact w.abv_resPrime_lt_one)

instance mod_char : CharP B p := (CharP.charP_iff_prime_eq_zero w.resPrime.property).mpr (mod_p w)

instance res_char : CharP (ResidueField R) p := by
  refine (CharP.charP_iff_prime_eq_zero w.resPrime.property).mpr ?_
  rw [← map_natCast (residue R),small]
  exact w.abv_resPrime_lt_one

lemma finite_residue : Finite (ResidueField R) := by
  unfold integers
  rw [← w.valuationSubringAtPrime_eq_valuationSubring]
  have := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
    (w.valuationSubringAtPrime K)).toEquiv

end TameRing

section TameParameter
open Filter Topology Module IsLocalRing
open OAI.NumberTheory.Transcendence.Arith
open Descent

variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)

local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

def parameter : R :=
  ⟨(w.exists_abv_eq_step_zpow (-1)).choose, (mem w _).mpr (by
    rw [(w.exists_abv_eq_step_zpow (-1)).choose_spec,zpow_neg_one]
    exact inv_le_one_of_one_le₀ w.one_lt_step.le)⟩

local notation "π" => parameter w

lemma size : w.abv (π : K) = w.step⁻¹ :=
  (w.exists_abv_eq_step_zpow (-1)).choose_spec.trans (zpow_neg_one _)

lemma parameter_ne : (π : K) ≠ 0 := (w.abv.pos_iff).mp
  ((inv_pos.mpr w.step_pos).trans_eq (size w).symm)

lemma ramified : w.abv ((π : K)^w.e) = w.abv (p : K) := by
  rw [map_pow,size,inv_pow,w.step_pow_e,w.abv_resPrime]

lemma nilpotent : r π ^ w.e = 0 := by
  rw [← map_pow,mod_iff]
  exact (ramified w).le

lemma parameter_dvd (x : R) : π ∣ x ↔ residue R x = 0 := by
  rw [divides,small,size]
  refine ⟨fun h => h.trans_lt (inv_lt_one_of_one_lt₀ w.one_lt_step),fun h => ?_⟩
  by_cases hx : x.val = 0
  · rw [hx,map_zero]; exact (inv_pos.mpr w.step_pos).le
  rw [w.abv_eq_step hx,← zpow_zero w.step,zpow_lt_zpow_iff_right₀ w.one_lt_step] at h
  rw [w.abv_eq_step hx,← zpow_neg_one]
  exact zpow_le_zpow_right₀ w.one_lt_step.le (Int.le_sub_one_of_lt h)

local instance prime_fact : Fact (Nat.Prime p) := ⟨w.resPrime.property⟩

/-- Frobenius lifts the residue coefficients into R/p. -/
def coefficient : R →+* B := (frobenius B p).comp r

lemma coeff_apply (x : R) : coefficient w x = r x ^ p := rfl

lemma coeff_unit (hp : w.e ≤ p) (x : R) : coefficient w x = 0 ∨ IsUnit (coefficient w x) := by
  rw [coeff_apply]
  by_cases h : residue R x = 0
  · obtain ⟨a,ha⟩ := (parameter_dvd w x).mpr h
    left
    rw [ha,map_mul,mul_pow,pow_eq_zero_of_le hp (nilpotent w),zero_mul]
  · exact Or.inr (((residue_ne_zero_iff_isUnit _).mp h).map r |>.pow _)

/-- One step of a p-th-power expansion in an arbitrary uniformizer. -/
lemma digit (x : R) : ∃ a y : R, x = a ^ p + π * y := by
  have := finite_residue w
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective
    (frobenius (ResidueField R) p).injective (residue R x)
  obtain ⟨b,rfl⟩ := residue_surjective a
  obtain ⟨y,hy⟩ := (parameter_dvd w (x - b ^ p)).mpr (by
    rw [map_sub,map_pow,sub_eq_zero]; exact ha.symm)
  exact ⟨b,y,(sub_eq_iff_eq_add'.mp hy)⟩

end TameParameter

section TameDerivation
open Filter Topology Module IsLocalRing
open OAI.NumberTheory.Transcendence.Arith
open Descent

variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)

local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

open Polynomial

/-- Polynomial coordinates suffice even before an unramified extension:
the coefficient ring is the image of Frobenius. -/
theorem generates : Function.Surjective (eval₂RingHom (coefficient w) t) := by
  let e := eval₂RingHom (coefficient w) t
  have h (n : ℕ) (z : B) (hz : z * t^n = 0) (x : R) : ∃ P : R[X], z * r x = z * e P := by
    induction n generalizing z x with
    | zero =>
      rw [pow_zero,mul_one] at hz
      exact ⟨0,by rw [hz,zero_mul,zero_mul]⟩
    | succ n ih =>
      obtain ⟨a,y,rfl⟩ := digit w x
      rw [pow_succ',← mul_assoc] at hz
      obtain ⟨P,hP⟩ := ih (z*t) hz y
      refine ⟨C a + X * P,?_⟩
      rw [map_add,map_pow,map_mul,map_add,map_mul,show e X = t from eval₂_X ..,
        show e (C a) = r a ^ p from eval₂_C ..,mul_add,mul_add,← mul_assoc,← mul_assoc,hP]
  intro y
  obtain ⟨x,rfl⟩ := (show Function.Surjective r from Ideal.Quotient.mk_surjective) y
  obtain ⟨P,hP⟩ := h w.e 1 (by rw [one_mul,nilpotent]) x
  exact ⟨P,by simpa only [one_mul] using hP.symm⟩

/-- X d/dX on R/p for X = π, before normalizing dlog p to be 1. -/
def differential (hp : w.e < p) : EulerDerivation (coefficient w) t :=
  Classical.choice (make_derivation _ _ (coeff_unit w hp.le) ⟨_,nilpotent w⟩ (generates w))

end TameDerivation

section UnitPart
open Filter Topology Module IsLocalRing
open OAI.NumberTheory.Transcendence.Arith
open Descent

variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)

local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

lemma ord_zero : ord w 0 = 0 := by
  have h := ord_eq w 0
  rw [map_zero,Real.log_zero] at h
  exact Int.cast_eq_zero.mp (neg_eq_zero.mp
    ((mul_eq_zero.mp h.symm).resolve_right (step_fin_pos w).ne'))

lemma ord_prime : ord w p = (w.e : ℤ) := by
  have h := ord_eq w (p : K)
  rw [← ramified,map_pow,size,Real.log_pow,Real.log_inv,← step_eq_log,mul_neg,← neg_mul] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_natCast]
  exact (neg_inj.mp (mul_right_cancel₀ (step_fin_pos w).ne' h)).symm

lemma value_eq {x : K} (hx : x ≠ 0) :
    w.abv x = w.abv (π : K) ^ ord w x := by
  apply Real.log_injOn_pos (w.abv.pos hx) (zpow_pos (w.abv.pos (parameter_ne w)) _)
  rw [ord_eq,Real.log_zpow,size,Real.log_inv,step_eq_log,mul_neg,neg_mul]

lemma nonneg (x : R) : 0 ≤ ord w x.val := by
  by_cases hx : x.val = 0
  · rw [hx,ord_zero]
  have h := (mem w _).mp x.property
  rwa [value_eq w hx,size,zpow_le_one_iff_right_of_lt_one₀ (inv_pos.mpr w.step_pos)
    (inv_lt_one_of_one_lt₀ w.one_lt_step)] at h

def part (x : K) : R :=
  ⟨x / (π : K) ^ ord w x,(mem w _).mpr (by
    by_cases hx : x = 0
    · rw [hx,zero_div,map_zero]; exact zero_le_one
    rw [map_div₀,map_zpow₀,← value_eq w hx,div_self (w.abv.pos hx).ne'])⟩

local notation "u" => part w

lemma part_zero : u 0 = 0 := Subtype.ext (zero_div _)

lemma part_one : u 1 = 1 := by
  apply Subtype.ext
  change (1 : K) / (π : K) ^ ord w 1 = 1
  rw [ord_unit (map_one _),zpow_zero,div_one]

lemma part_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : u (x*y) = u x * u y := by
  apply Subtype.ext
  change x*y / (π : K) ^ ord w (x*y) =
    x / (π : K) ^ ord w x * (y / (π : K) ^ ord w y)
  rw [ord_mul _ hx hy,zpow_add₀ (parameter_ne w),div_mul_div_comm]

lemma part_inv {x : K} (hx : x ≠ 0) : u x * u x⁻¹ = 1 := by
  rw [← part_mul w hx (inv_ne_zero hx),mul_inv_cancel₀ hx,part_one]

lemma parameter_part (x : K) : (π : K) ^ ord w x * (u x : K) = x :=
  mul_div_cancel₀ _ (zpow_ne_zero _ (parameter_ne w))

lemma integral_part (x : R) : π ^ (ord w x.val).toNat * u x = x := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul,SubmonoidClass.coe_pow,← zpow_natCast,Int.toNat_of_nonneg (nonneg w x)]
  exact parameter_part w x

end UnitPart

end VojtaGVF.Tame
