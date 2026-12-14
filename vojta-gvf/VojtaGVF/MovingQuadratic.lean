module

public import VojtaGVF.RelativeDifferent
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
§2 の「動く分岐拡大」への注意を試す例。次数は常に高々二でありながら、
切断計数の差は高さに比例する。
-/

@[expose] public section
noncomputable section
open Filter Topology Module Polynomial IntermediateField NumberField
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Tower
open Different Joint
variable {K : Type} [Field K] [NumberField K]

variable (p : Nat.Primes)

/-- `0` への接触を点 `p` で測る。 -/
def atPrime (K : Type) [Field K] [NumberField K] : Place K → ℝ :=
  fun w => -Real.log (w.abv (p.val : K))

theorem atPrime_count (K : Type) [Field K] [NumberField K] {e : ℕ}
    (he : ∀ v : FinPlace K, v.resPrime = p → v.e = e) :
    count (atPrime p K) = Real.log p.val / e := by
  have ht := congrArg (· * (Real.log p.val / e)) (Place.sum_weight_base K (some p))
  rw [one_mul, finsum_mul] at ht
  refine Eq.trans ?_ ht
  apply finsum_congr
  rintro (v|v)
  · simp [once, Place.base, step]
  · have h : 0 < atPrime p K v.place ↔ v.resPrime = p := by
      have h₀ : (p.val : K) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.pos.ne'
      have h := (v.abv_lt_one_iff (p.val : 𝓞 K)).trans (v.prime_mem_iff p.val p.property)
      rw [RingOfIntegers.coe_eq_algebraMap, map_natCast] at h
      change 0 < -Real.log (v.abv (p.val : K)) ↔ _
      rw [neg_pos, Real.log_neg_iff (v.abv.pos h₀), h]
      exact Subtype.val_inj
    change v.place.weight * once v.place (atPrime p K v.place) =
      (if some v.resPrime = some p then v.place.weight else 0) * _
    simp only [once, h, Option.some.injEq]
    split
    · rename_i hv
      rw [step_fin, he v hv, hv]
    · rw [mul_zero, zero_mul]

theorem small_degree {v : FinPlace K} : v.e ≤ finrank ℚ K :=
  (Nat.le_mul_of_pos_right v.e v.f_pos).trans v.place.deg_le_finrank

theorem quadratic_e {α : K} (hx : α^2 = p.val) (hd : finrank ℚ K ≤ 2)
    (v : FinPlace K) (hv : v.resPrime = p) : v.e = 2 := by
  subst p
  have hp : (1:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.one_lt
  have h := congrArg v.abv hx
  rw [map_pow, v.abv_resPrime] at h
  have hz : v.abv α ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide)] at h
    exact (inv_pos.mpr (zero_lt_one.trans hp)).ne h
  have hlog := congrArg Real.log h
  rw [Real.log_pow, Real.log_inv, Nat.cast_ofNat] at hlog
  have hpos := Real.log_pos hp
  have hne : v.abv α ≠ 1 := by intro e; rw [e,Real.log_one] at hlog; linarith
  have hstep := (ticks v.place _).le_abs_log ((v.abv.nonneg _).lt_of_ne hz.symm) hne
  change step v.place ≤ |Real.log (v.abv α)| at hstep
  rw [step_fin, abs_of_neg (by linarith : Real.log (v.abv α) < 0)] at hstep
  have : v.e ≠ 1 := by intro e; rw [e, Nat.cast_one, div_one] at hstep; linarith
  have h₁ := (small_degree (v := v)).trans hd
  have h₂ := v.e_pos
  omega

/-- 任意の有理素数について、同じ有理点の同じ境界への切断計数が
二次体ではちょうど半分になる。 -/
theorem moving_quadratic :
    count (atPrime p ℚ) = Real.log p.val ∧
    ∃ K : IntermediateField ℚ ℝ, ∃ _ : NumberField K,
      finrank ℚ K = 2 ∧ (∃ α : K, α^2 = p.val) ∧
      count (atPrime p K) = Real.log p.val / 2 ∧
      Real.log p.val / 2 ≤ disc K - disc ℚ := by
  have e : count (atPrime p ℚ) = Real.log p.val := by
    rw [atPrime_count p ℚ (e := 1), Nat.cast_one, div_one]
    intro v _
    exact Nat.le_antisymm (small_degree.trans (finrank_self ℚ).le) v.e_pos
  let r := Real.sqrt p.val
  let P : ℚ[X] := X^2 - C (p.val : ℚ)
  have hp : P.Monic := monic_X_pow_sub_C _ (by decide)
  have h : aeval r P = 0 := by
    simp [r, P, Real.sq_sqrt (Nat.cast_nonneg p.val)]
  have hi : IsIntegral ℚ r := ⟨P,hp,h⟩
  let K := ℚ⟮r⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hd : finrank ℚ K ≤ 2 := by
    rw [show finrank ℚ K = _ from adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ r h) hp.ne_zero).trans natDegree_X_pow_sub_C.le
  let x : K := ⟨r, mem_adjoin_simple_self _ _⟩
  have hx : x^2 = p.val := by
    ext
    simp [x, r, Real.sq_sqrt (Nat.cast_nonneg p.val)]
  have he := quadratic_e p hx hd
  have eq : count (atPrime p K) = Real.log p.val / 2 := by
    simpa only [Nat.cast_ofNat] using atPrime_count p K he
  obtain ⟨w,hw⟩ := Place.base_surjective (K := K) (some p)
  have hd' : 2 ≤ finrank ℚ K := by
    cases w with
    | inf v => cases hw
    | fin v => exact (he v (Option.some.inj hw)).ge.trans small_degree
  refine ⟨e,K, inferInstance, hd.antisymm hd', ⟨x,hx⟩,eq,?_⟩
  have hf : Function.HasFiniteSupport (atPrime p ℚ) :=
    (Place.hasFiniteSupport_log (p.val : ℚ)).neg
  have hr := (relative_bounds (algebraMap ℚ K) hf).2
  have he' : atPrime p ℚ ∘ Place.comap (algebraMap ℚ K) = atPrime p K := by
    funext v
    simp [atPrime, Place.abv_comap]
  rw [he',e,eq] at hr
  linarith

end VojtaGVF.Tower
