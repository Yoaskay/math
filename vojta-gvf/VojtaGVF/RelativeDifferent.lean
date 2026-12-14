module

public import VojtaGVF.Tower
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
相対 different に対する `pow_sub_one_dvd_differentIdeal` と判別式の推移性を組み合わせる。
拡大前後で同じ評価点を用いる場合の `N^{(1)} + d` の単調性。
-/

@[expose] public section
noncomputable section
open Filter Topology Function Module NumberField FractionalIdeal
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.Tower
open Different Joint
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

section Relative
variable [algKL : Algebra K L]

local notation "δ" => differentIdeal (𝓞 K) (𝓞 L)

/-- 判別式差を相対 different の絶対ノルムで測る。 -/
theorem relative_disc (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    disc L - disc K =
      Real.log (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))) / finrank ℚ L := by
  have e := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have h := congrArg (fun n : ℕ => (n : ℝ)) e
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at h
  have hK : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr <| discr_ne_zero _)
  have hL : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr <| discr_ne_zero _)
  rw [h] at hL
  have hF : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos (R := ℚ) (M := K)
  have hE : 0 < (finrank K L : ℝ) := by exact_mod_cast finrank_pos (R := K) (M := L)
  rw [disc, disc, h, Real.log_mul (left_ne_zero_of_mul hL) (pow_ne_zero _ hK), Real.log_pow,
    ← finrank_mul_finrank ℚ K L, Nat.cast_mul]
  field_simp
  ring

attribute [local instance] FractionRing.liftAlgebra

private lemma rel_ne : (δ : FracIdeal L) ≠ 0 :=
  coeIdeal_ne_zero.mpr differentIdeal_ne_bot

private lemma rel_le (v : FinPlace L) : δ ≤ v.asIdeal ^ (v.relE (algebraMap K L) - 1) := by
  have hp := Ideal.under_ne_bot (𝓞 K) v.ne_bot
  apply Ideal.dvd_iff_le.mp
  apply pow_sub_one_dvd_differentIdeal (𝓞 K) _ _ hp
  change v.asIdeal ^ v.asIdeal.ramificationIdx (𝓞 K) ∣ _
  rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
  exact Ideal.le_pow_ramificationIdx'

private lemma increment_le (v : FinPlace L) :
    ram v.place - ram (v.place.comap (algebraMap K L)) ≤ -Real.log (v.radius δ) := by
  have hd := Real.log_le_log (v.radius_pos (rel_ne (K := K)))
    (v.radius_mono ((coeIdeal_le_coeIdeal L).mpr (rel_le v)))
  have hn : (v.asIdeal : FracIdeal L) ≠ 0 := coeIdeal_ne_zero.mpr v.ne_bot
  rw [coeIdeal_pow, map_pow, Real.log_pow, v.radius_eq hn, count_self, zpow_neg, zpow_one,
    Real.log_inv, mul_neg, ← step_eq_log, Nat.cast_sub (FinPlace.relE_pos (algebraMap K L) v),
    Nat.cast_one, sub_mul, one_mul] at hd
  rw [← step_loss, step_map]
  change (v.relE (algebraMap K L) : ℝ) * step v.place - _ ≤ _
  exact le_neg.mpr hd

include algKL in
private lemma tame_algebra : tame L - tame K ≤ disc L - disc K := by
  let i := algebraMap K L
  have h₁ : HasFiniteSupport (fun w : Place L => w.weight * ram w) :=
    finiteSupport_ram.mul_right _
  have h₂ : HasFiniteSupport (fun w : Place L => w.weight * ram (w.comap i)) :=
    (Place.hasFiniteSupport_comap i finiteSupport_ram).mul_right _
  have h := h₁.sub h₂
  have hn := rel_ne (K := K) (L := L)
  have hd := FinPlace.log_absNorm hn
  rw [coeIdeal_absNorm, Rat.cast_natCast] at hd
  rw [tame, tame, ← Place.weighted_comap i finiteSupport_ram, ← finsum_sub_distrib h₁ h₂,
    relative_disc K L, hd, div_eq_mul_inv, finsum_mul]
  change (∑ᶠ w, ((fun w : Place L => w.weight * ram w) -
    (fun w : Place L => w.weight * ram (w.comap i))) w) ≤ _
  rw [Place.finsum_split h, Finset.sum_eq_zero (fun _ _ => sub_self _), zero_add]
  refine finsum_le_finsum (h.preimage Place.fin_injective.injOn) ?_ ?_
  · apply eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius hn] with v hv
    simp [hv]
  · intro v
    simp only [Pi.sub_apply, ← mul_sub]
    refine (mul_le_mul_of_nonneg_left (increment_le v) v.place.weight_pos.le).trans_eq ?_
    rw [Place.weight, div_mul_eq_mul_div, mul_neg, div_eq_mul_inv]
    rfl

end Relative

/-- 野生分岐の補正を含めた判別式差。次数の上界も定数誤差もない。 -/
theorem relative_bounds (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    0 ≤ count f - count (f ∘ Place.comap i) ∧
      count f - count (f ∘ Place.comap i) ≤ disc L - disc K := by
  let := i.toAlgebra
  have h := count_bounds i hf
  exact ⟨h.1, h.2.trans (tame_algebra (K := K) (L := L))⟩

/-- 切断計数が減少しても、Vojta 不等式の右辺では判別式がその差を補う。 -/
theorem count_plus_disc (i : K →+* L) {I J : Type} [Fintype I] [Fintype J]
    (x : I → K) (y : J → K) :
    count (contact x y) + disc K ≤ count (contact (i ∘ x) (i ∘ y)) + disc L := by
  let := i.toAlgebra
  linarith only [(count_contact i x y).2, tame_algebra (K := K) (L := L)]

end VojtaGVF.Tower
