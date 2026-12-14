module

public import VojtaGVF.Realization
public import OAI.NumberTheory.Transcendence.Arith.Place.Approx
public import Mathlib.RingTheory.DedekindDomain.Different
import OAI.NumberTheory.Transcendence.Arith.Geometry.HermiteProof
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

section Different
open Filter Topology Function Module NumberField FractionalIdeal
namespace VojtaGVF.Different
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "Δ" => (differentIdeal ℤ (𝓞 K) : FracIdeal K)

/-- A fixed integer for the entire family, independent of K and its primes. -/
def multiplier (r : ℕ) := r.factorial ^ r

theorem pos (r : ℕ) : 0 < multiplier r := pow_pos (Nat.factorial_pos _) _

private lemma prev_step (v : FinPlace K) {x : K} (h : v.abv x < (v.resPrime.val : ℝ)) :
    Real.log (v.abv x) ≤ ram v.place := by
  by_cases hx : x = 0
  · simpa only [hx,map_zero,Real.log_zero] using ram_nonneg v.place
  have hp : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
  have hn : v.abv (v.resPrime.val * x) < 1 := by
    rw [map_mul,v.abv_resPrime,inv_mul_lt_iff₀ hp,mul_one]
    exact h
  have ht : 0 < v.abv (v.resPrime.val * x) := by
    rw [map_mul,v.abv_resPrime]
    exact mul_pos (inv_pos.mpr hp) (v.abv.pos hx)
  have h₁ := (ticks v.place _).le_abs_log ht hn.ne
  change step v.place ≤ |Real.log (v.abv _)| at h₁
  rw [abs_of_neg (Real.log_neg ht hn),map_mul,v.abv_resPrime,Real.log_mul
    (inv_pos.mpr hp).ne' (v.abv.pos hx).ne', Real.log_inv] at h₁
  linarith only [h₁, ram_add_step v]

private lemma local_bound (hr : finrank ℚ K ≤ r) (v : FinPlace K)
    {x : K} (hx : x ∈ dual ℤ ℚ (1 : FracIdeal K)) :
    v.abv (x * multiplier r) < (v.resPrime.val : ℝ) := by
  let p := v.resPrime
  have : Fact p.val.Prime := ⟨p.property⟩
  let a : PPlace K p.val := ⟨v, rfl⟩
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hs (k : ℕ) (hk : finrank ℚ K < p.val ^ k) : v.abv x < (p.val : ℝ)^k := by
    rw [show v = a.val from rfl, ← a.norm_embedding]
    exact Hermite.dual_small hx _ _ a.embedding.toRatAlgHom hk
  have hi (n : ℕ) : v.abv (n : K) ≤ 1 :=
    v.abv_le_one ⟨(n : K), isIntegral_natCast n⟩
  rw [map_mul]
  by_cases he : p.val ≤ r
  · have hd := hr.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.property.two_le r))
    obtain ⟨z,hz⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial p.property.pos he) r
    rw [multiplier,hz,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,v.abv_resPrime,inv_pow]
    have hn : 0 < (p.val : ℝ) := one_pos.trans hp
    refine LT.lt.trans_le ?_ hp.le
    calc
      _ ≤ v.abv x * ((p.val : ℝ)^r)⁻¹ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (hi z)) (v.abv.nonneg _)
      _ < 1 := by rw [← div_eq_mul_inv,div_lt_one (by positivity)]; exact hs r hd
  · exact (mul_le_of_le_one_right (v.abv.nonneg _) (hi _)).trans_lt
      (by simpa using hs 1 (by rw [pow_one]; omega))

/-- The different exponent exceeds e−1 by an error paid for by one fixed
integer. At primes larger than r it gives equality with the tame term. -/
theorem different_le (hr : finrank ℚ K ≤ r) (v : FinPlace K) :
    -Real.log (FinPlace.radius v Δ) ≤ ram v.place + |Real.log (v.abv (multiplier r))| := by
  obtain ⟨x,hx,he⟩ := v.exists_abv_eq_radius (dual ℤ ℚ (1 : FracIdeal K))
  have ht := prev_step v (local_bound hr v hx)
  have hp := v.radius_pos (dual_ne_zero ℤ ℚ (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))
  have hn : (multiplier r : K) ≠ 0 := Nat.cast_ne_zero.mpr (pos r).ne'
  rw [map_mul,he,Real.log_mul hp.ne' (v.abv.pos hn).ne'] at ht
  rw [coeIdeal_differentIdeal ℤ ℚ, map_inv₀,Real.log_inv,neg_neg]
  linarith only [ht,neg_le_abs (Real.log (v.abv (multiplier r)))]

def localDiff : Place K → ℝ
  | .inf _ => 0
  | .fin v => -Real.log (FinPlace.radius v Δ)

def disc (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |NumberField.discr K| / finrank ℚ K

def tame (K : Type) [Field K] [NumberField K] : ℝ :=
  ∑ᶠ v : Place K, v.weight * ram v

private lemma diff_ne : Δ ≠ 0 := coeIdeal_ne_zero.2 differentIdeal_ne_bot

private lemma finite : HasFiniteSupport (localDiff (K := K)) := by
  apply eventually_cofinite.mp
  apply Place.eventually_iff_fin.mpr
  filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
  change -Real.log (v.radius Δ) = 0
  rw [hv,Real.log_one,neg_zero]

/-- Root discriminant, with the same local weights as the truncated counts. -/
theorem disc_eq (K : Type) [Field K] [NumberField K] :
    disc K = ∑ᶠ w : Place K, w.weight * localDiff w := by
  have hd := FinPlace.log_absNorm (diff_ne (K := K))
  rw [coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_natCast, Nat.cast_natAbs, Int.cast_abs] at hd
  have hf : HasFiniteSupport (fun w : Place K => w.weight * localDiff w) := finite.mul_right _
  rw [disc,hd,div_eq_mul_inv,finsum_mul,Place.finsum_split hf,
    Finset.sum_eq_zero (fun _ _ => mul_zero _), zero_add]
  apply finsum_congr
  intro v
  rw [localDiff, Place.weight, div_mul_eq_mul_div, mul_neg, div_eq_mul_inv]
  rfl

/-- Uniform O(1) discrepancy between the exact discriminant and the
tame sum. This includes the wild primes, even when the fields vary. -/
theorem bounded (hr : finrank ℚ K ≤ r) :
    0 ≤ disc K - tame K ∧ disc K - tame K ≤ 2 * height (multiplier r : ℚ) := by
  refine ⟨sub_nonneg.mpr ram_sum_le, sub_le_iff_le_add'.mpr ?_⟩
  rw [disc_eq, ← height_map (algebraMap ℚ K) (multiplier r : ℚ),map_natCast,
    ← ArithmeticLimit.abs_log_sum,tame]
  have hr' : HasFiniteSupport (fun w : Place K => w.weight * ram w) :=
    finiteSupport_ram.mul_right _
  have ha : HasFiniteSupport (fun w : Place K => w.weight * |Real.log (w.abv (multiplier r))|) :=
    (Place.hasFiniteSupport_log (multiplier r : K)).subset
      (fun w hw hz => hw (by simp [hz]))
  rw [← finsum_add_distrib hr' ha]
  refine finsum_le_finsum (finite.mul_right _) (hr'.add ha) fun w => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ w.weight_pos.le
  cases w with
  | inf _ => exact add_nonneg le_rfl (abs_nonneg _)
  | fin v => exact different_le hr v

/-- No wild or infinitely ramified residue can create an error in the
normalized discriminant. No bound on the discriminant itself is needed. -/
theorem tends_zero {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {H : ι → ℝ} {l : Filter ι} (hh : Tendsto H l atTop)
    (hd : ∀ i, finrank ℚ (F i) ≤ r) :
    Tendsto (fun i => (disc (F i) - tame (F i)) / H i) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hh.const_div_atTop (2 * height (multiplier r : ℚ))) ?_ ?_
  · filter_upwards [hh.eventually (eventually_ge_atTop 0)] with i hi
    exact div_nonneg (bounded (hd i)).1 hi
  · filter_upwards [hh.eventually (eventually_ge_atTop 0)] with i hi
    exact div_le_div_of_nonneg_right (bounded (hd i)).2 hi

end VojtaGVF.Different

end Different

section Discriminant
open Filter Topology MeasureTheory Module
open scoped ENNReal
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (Controlled)
namespace VojtaGVF.Adelic
open Distribution Different Joint

variable {ι E : Type} {F : ι → Type} [Field E]
  [∀ i, Field (F i)] [∀ i, NumberField (F i)] {u : Ultrafilter ι}
  {H : ι → ℝ} {φ : E →+* Ultrafield u F} {r : ℕ}

def ramCost (z : Site F) := ram z.2

theorem ramBudget (hh : Tendsto H u atTop) (hb : ∃ C, ∀ᶠ i in u, disc (F i) ≤ C * H i) :
    Budget u H weight (ramCost (F := F)) := by
  obtain ⟨C,hC⟩ := hb
  refine finiteBudget (fun _ => finiteSupport_ram) hh ⟨C,?_⟩
  filter_upwards [hC] with i hi
  simp only [ramCost,abs_of_nonneg (ram_nonneg _)]
  exact ram_sum_le.trans hi

/-- The continuous extension of the excess ramification index e−1. -/
theorem extend_index (u : Ultrafilter ι) (hd : ∀ i, finrank ℚ (F i) ≤ r) :
    ∃ k : C(Fibre u F, ℕ), ∀ v : Fibre u F, ∀ᶠ z in (v.val : Filter (Site F)), excess z.2 = k v := by
  let f (z : Site F) : Fin (r+1) :=
    ⟨excess z.2,Nat.lt_succ_of_le ((excess_le z.2).trans (hd z.1))⟩
  let g (v : Fibre u F) := Ultrafilter.extend f v.val
  have hc : Continuous g := (continuous_ultrafilter_extend f).comp continuous_subtype_val
  refine ⟨⟨fun v => (g v).val,(continuous_of_discreteTopology (f := Fin.val)).comp hc⟩,fun v => ?_⟩
  have ht : Tendsto f v.val (𝓝 (g v)) := ultrafilter_extend_eq_iff.mp rfl
  exact (ht.eventually (show ∀ᶠ x in 𝓝 (g v), x = g v by rw [nhds_discrete]; exact rfl)).mono
    fun _ he => congrArg Fin.val he

namespace System

variable [Countable E] (A : System u H φ)

/-- The exact discriminant density on the joint fibre. It is continuous
and finite everywhere, including the case 0 · ∞ = 0. -/
theorem discriminant (hd : ∀ i, finrank ℚ (F i) ≤ r) (hc : Controlled u A.D.s ramCost) :
    ∃ k : C(Fibre u F, ℕ), (∀ v : Fibre u F, ∀ᶠ z in (v.val : Filter (Site F)), excess z.2 = k v) ∧
      (∀ v, k v * gap A.asLimit v ≠ ∞) ∧
      Continuous (fun v => (k v * gap A.asLimit v).toReal) ∧
      Integrable (fun v => (k v * gap A.asLimit v).toReal) A.D.μ ∧
      Tendsto (fun i => disc (F i) / H i) u
        (𝓝 (∫ v, (k v * gap A.asLimit v).toReal ∂A.D.μ)) := by
  obtain ⟨k,hk⟩ := extend_index u hd
  obtain ⟨g,hi,hg,ht⟩ := A.D.integral ramCost hc
  have he (v : Fibre u F) : ENNReal.ofReal (g v) = k v * gap A.asLimit v := by
    apply tendsto_nhds_unique (ENNReal.tendsto_ofReal (hg v))
    refine (ENNReal.Tendsto.const_mul (gap_limit A.asLimit v)
      (Or.inr (ENNReal.natCast_ne_top (k v)))).congr' ?_
    filter_upwards [hk v] with z hz
    change (k v : ℝ≥0∞) * ENNReal.ofReal (step z.2 / A.D.s z) =
      ENNReal.ofReal (ram z.2 / A.D.s z)
    rw [ram_eq,hz,mul_div_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  have heq : (fun v => (k v * gap A.asLimit v).toReal) = ⇑g := by
    funext v
    rw [← he, ENNReal.toReal_ofReal]
    exact ge_of_tendsto' (hg v) fun z => div_nonneg (ram_nonneg _) (A.D.pos z).le
  refine ⟨k,hk,fun v => (he v).symm.trans_ne ENNReal.ofReal_lt_top.ne,?_⟩
  rw [heq]
  refine ⟨g.continuous,hi,?_⟩
  have he' := (tends_zero A.growth hd).add ht
  rw [zero_add] at he'
  refine he'.congr fun i => ?_
  have hs : Function.HasFiniteSupport (fun w : Place (F i) => w.weight * ram w) :=
    finiteSupport_ram.mul_right _
  simp only [ramCost,weight,tsum_eq_finsum hs,← add_div,tame,sub_add_cancel]

end System

open Projective

/-- The right side of (9.4). One measure, one ambient value group at each
point, and coefficient one on both the discriminant and the joint count.
The only size hypotheses are those needed to build the arithmetic space. -/
theorem final_formula [Countable E] (hh : Tendsto H u atTop)
    (hb : ∀ x, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    (hd : ∀ i, finrank ℚ (F i) ≤ r) (hc : ∃ C, ∀ᶠ i in u, disc (F i) ≤ C * H i)
    {A J : Type} [Fintype A] [Fintype J] [Nonempty J] {B : J → Type} [∀ j, Fintype (B j)]
    (d : J → ℕ) (q : ∀ j, B j → A → ℕ) (hq : ∀ j b, ∑ i, q j b i = d j)
    {x : A → E} {a : ∀ j, B j → E} (hx : x ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hy : ∀ j, evaluate q x a j ≠ 0)
    {X : A → ∀ i, F i} {C : ∀ j, B j → ∀ i, F i}
    (hX : ∀ t, Ultrafield.mk (X t) = φ (x t))
    (hC : ∀ j t, Ultrafield.mk (C j t) = φ (a j t)) :
    ∃ S : System u H φ, ∃ k : C(Fibre u F, ℕ),
      (∀ v : Fibre u F, ∀ᶠ z in (v.val : Filter (Site F)), excess z.2 = k v) ∧
      (∀ v, k v * gap S.asLimit v ≠ ∞) ∧
      let lam v := lambda (S.abs v) d x a (evaluate q x a)
      Tendsto (fun i => (disc (F i) + ∑ᶠ w : Place (F i), w.weight *
        localCount w d q (fun t => X t i) (fun j t => C j t i)) / H i) u
        (𝓝 (∫ v, (k v * gap S.asLimit v).toReal + cutoff (lam v) (gap S.asLimit v) ∂S.D.μ)) := by
  obtain ⟨S,hr⟩ := construct hh φ hb (fun _ : Unit => ramCost) (fun _ => ramBudget hh hc)
  obtain ⟨k,hk,hf,_,hi,ht⟩ := S.discriminant hd (hr ())
  have he := cutoff_formula S.asLimit d q hq hx ha hy hX hC
  refine ⟨S,k,hk,hf,?_⟩
  dsimp only
  erw [integral_add hi he.2.1]
  exact (ht.add he.2.2).congr fun i => (add_div ..).symm

end VojtaGVF.Adelic

end Discriminant
