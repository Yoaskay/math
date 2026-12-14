module

public import VojtaGVF.Discriminant
public import VojtaGVF.LinearSystem
public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
§2 末尾の評価体の指定。接触を表す関数が引き戻される場合、
切断計数の変化を相対分岐指数で測る。全ての命題は有限段の等式または不等式。
-/

@[expose] public section
noncomputable section
open Filter Topology Function Module
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.Tower
open Different Joint
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (i : K →+* L)

/-- 相対分岐指数。無限素点では一段の費用が零なので 1 と置く。 -/
def index : Place L → ℕ
  | .inf _ => 1
  | .fin v => v.relE i

theorem index_pos (w : Place L) : 0 < index i w := by
  cases w with
  | inf _ => exact Nat.one_pos
  | fin w => exact w.relE_pos i

/-- 下の一段は上の `e` 段。 -/
theorem step_map (w : Place L) :
    step (w.comap i) = index i w * step w := by
  cases w with
  | inf _ => exact (mul_zero _).symm
  | fin w =>
    change step (w.comap i).place = w.relE i * step w.place
    rw [step_eq_log, step_eq_log, ← Real.log_pow, FinPlace.step_pow_relE (i := i) rfl]

theorem step_le (w : Place L) : step w ≤ step (w.comap i) := by
  rw [step_map]
  exact le_mul_of_one_le_left (step_nonneg _) (by exact_mod_cast index_pos i w)

theorem step_loss (w : Place L) : step (w.comap i) - step w = ram w - ram (w.comap i) := by
  cases w with
  | inf _ => rfl
  | fin w =>
    have h := ram_add_step (w.comap i)
    rw [FinPlace.resPrime_comap] at h
    change step (w.comap i).place - step w.place = ram w.place - ram (w.comap i).place
    linarith only [h, ram_add_step w]

/-- `c_v` の局所的な次数公式。 -/
theorem local_mass (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then (index i w : ℝ) * (w.weight * step w)
      else 0) = v.weight * step v := by
  rw [← Place.sum_weight_comap i v, finsum_mul]
  refine finsum_congr fun w => ?_
  split
  · rename_i h
    rw [← h, step_map]
    ring
  · rw [zero_mul]

/-- 正の接触があるところだけを一段で数える。 -/
def count (f : Place K → ℝ) := ∑ᶠ v, v.weight * once v (f v)

private lemma finite_once {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun v => once v (f v)) :=
  hf.subset fun v hv h => hv (by simp [once, show f v = 0 from h])

private lemma count_diff {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    count f - count (f ∘ Place.comap i) =
      ∑ᶠ w : Place L, (w.weight * once (w.comap i) (f (w.comap i)) -
        w.weight * once w (f (w.comap i))) := by
  have h := finite_once hf
  have h' := finite_once (Place.hasFiniteSupport_comap i hf)
  unfold count
  rw [← Place.weighted_comap i h]
  exact (finsum_sub_distrib
    ((Place.hasFiniteSupport_comap i h).mul_right Place.weight) (h'.mul_right Place.weight)).symm

/-- 拡大したときに切断計数から失われるのは、接触素点での `(e-1)c` だけ。 -/
theorem count_loss {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    count f - count (f ∘ Place.comap i) =
      ∑ᶠ w : Place L, ((index i w : ℝ) - 1) * (w.weight * once w (f (w.comap i))) := by
  rw [count_diff i hf]
  refine finsum_congr fun w => ?_
  unfold once
  rw [step_map]
  split <;> ring

theorem count_bounds {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    0 ≤ count f - count (f ∘ Place.comap i) ∧
    count f - count (f ∘ Place.comap i) ≤ tame L - tame K := by
  rw [count_diff i hf]
  have h := finite_once hf
  have h' := finite_once (Place.hasFiniteSupport_comap i hf)
  constructor
  · refine finsum_nonneg fun w => ?_
    rw [← mul_sub]
    apply mul_nonneg w.weight_pos.le
    unfold once
    split
    · exact sub_nonneg.mpr (step_le i w)
    · exact sub_nonneg.mpr le_rfl
  · have t := Place.hasFiniteSupport_comap i finiteSupport_ram
    rw [tame, tame, ← Place.weighted_comap i finiteSupport_ram]
    refine LE.le.trans_eq ?_ (finsum_sub_distrib (finiteSupport_ram.mul_right Place.weight)
      (t.mul_right Place.weight))
    refine finsum_le_finsum
      (((Place.hasFiniteSupport_comap i h).mul_right Place.weight).sub (h'.mul_right Place.weight))
      ((finiteSupport_ram.mul_right Place.weight).sub (t.mul_right Place.weight)) fun w => ?_
    simp only [← mul_sub, ← step_loss]
    apply mul_le_mul_of_nonneg_left _ w.weight_pos.le
    unfold once
    split
    · exact le_rfl
    · rw [sub_self]
      exact sub_nonneg.mpr (step_le i w)

/-- 切断計数の不変性は、接触した全ての場所での相対不分岐と同値。 -/
theorem count_eq_iff {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    count f = count (f ∘ Place.comap i) ↔
      ∀ w : FinPlace L, 0 < f (w.place.comap i) → w.relE i = 1 := by
  rw [← sub_eq_zero, count_loss i hf]
  let g (w : Place L) := ((index i w : ℝ) - 1) * (w.weight * once w (f (w.comap i)))
  have hg : HasFiniteSupport g :=
    ((finite_once (Place.hasFiniteSupport_comap i hf)).mul_right Place.weight).mul_right _
  have hp (w : Place L) : 0 ≤ g w := by
    apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast index_pos i w))
      (mul_nonneg w.weight_pos.le _)
    unfold once
    split
    · exact step_nonneg _
    · exact le_rfl
  change (∑ᶠ w, g w) = 0 ↔ _
  constructor
  · intro he w hw
    by_contra h
    have hlt : 1 < index i w.place :=
      lt_of_le_of_ne (index_pos i _) (Ne.symm h)
    have hpos : 0 < g w.place := by
      unfold g
      rw [once, ite_eq_left hw]
      exact mul_pos (sub_pos.mpr (by exact_mod_cast hlt))
        (mul_pos w.place.weight_pos (step_fin_pos w))
    rw [finsum_eq_sum g hg, Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hp w)] at he
    exact hpos.ne' (he _ (hg.mem_toFinset.mpr hpos.ne'))
  · intro h
    apply finsum_eq_zero_of_forall_eq_zero
    rintro (w|w)
    · simp [g, index]
    · by_cases hw : 0 < f (w.place.comap i)
      · simp [g, index, h w hw]
      · change (_:ℝ) * (w.place.weight * once w.place (f (w.place.comap i))) = 0
        rw [once, ite_eq_right hw, mul_zero, mul_zero]

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem log_max (w : Place L) (x : I → K) :
    logMax w.abv (i ∘ x) = logMax (w.comap i).abv x := by
  simp only [logMax, comp_apply, Place.abv_comap]

/-- 非切断の高さには、分岐による補正がない。 -/
theorem height (x : I → K) :
    (∑ᶠ w : Place L, w.weight * logMax w.abv (i ∘ x)) =
      ∑ᶠ v : Place K, v.weight * logMax v.abv x := by
  simp_rw [log_max i]
  exact Place.weighted_comap i (Place.hasFiniteSupport_log_abvMax (Set.finite_range x))

def contact (x : I → K) (y : J → K) (v : Place K) := logMax v.abv x - logMax v.abv y

theorem finite_contact (x : I → K) (y : J → K) : HasFiniteSupport (contact x y) :=
  (Place.hasFiniteSupport_log_abvMax (Set.finite_range x)).sub
    (Place.hasFiniteSupport_log_abvMax (Set.finite_range y))

theorem count_contact (x : I → K) (y : J → K) :
    0 ≤ count (contact x y) - count (contact (i ∘ x) (i ∘ y)) ∧
    count (contact x y) - count (contact (i ∘ x) (i ∘ y)) ≤ tame L - tame K := by
  have h : contact (i ∘ x) (i ∘ y) = contact x y ∘ Place.comap i := by
    funext w
    simp only [contact, log_max, comp_apply]
  rw [h]
  exact count_bounds i (finite_contact x y)

end VojtaGVF.Tower
