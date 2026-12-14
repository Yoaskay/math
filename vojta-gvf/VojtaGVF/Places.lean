module

public import VojtaGVF.Residue
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF

/-- Scaling by a power preserves an absolute value in the nonarchimedean
case. At real and complex places we take an exponent at most one. -/
def rescale {K : Type} [Field K] (a : AbsoluteValue K ℝ) {r : ℝ}
    (hr : 0 < r) (ha : r ≤ 1 ∨ IsNonarchimedean a) : AbsoluteValue K ℝ where
  toFun x := a x ^ r
  map_mul' x y := by rw [map_mul, Real.mul_rpow (a.nonneg _) (a.nonneg _)]
  nonneg' x := Real.rpow_nonneg (a.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (a.nonneg x), hr.ne']
  add_le' x y := by
    rcases ha with h | h
    · exact (Real.rpow_le_rpow (a.nonneg _) (a.add_le x y) hr.le).trans
        (Real.rpow_add_le_add_rpow (a.nonneg _) (a.nonneg _) hr.le h)
    · refine (Real.rpow_le_rpow (a.nonneg _) (h x y) hr.le).trans ?_
      rw [Real.rpow_max (a.nonneg _) (a.nonneg _) hr.le]
      exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (a.nonneg _) _))
        (le_add_of_nonneg_left (Real.rpow_nonneg (a.nonneg _) _))

namespace Places

variable {K : Type} [Field K] [NumberField K]

/-- A harmless adjustment on those infinite places where the scale is less
than one. These pairs disappear on every spot used in the proof. -/
def den (w : Place K) (s : ℝ) : ℝ :=
  match w with
  | .inf _ => max 1 s
  | .fin _ => s

omit [NumberField K] in
lemma den_pos (w : Place K) {s : ℝ} (hs : 0 < s) : 0 < den w s := by
  cases w
  · exact lt_max_of_lt_right hs
  · exact hs

def scaled (w : Place K) {s : ℝ} (hs : 0 < s) : AbsoluteValue K ℝ :=
  rescale w.abv (inv_pos.mpr (den_pos w hs)) (by
    cases w with
    | inf _ => exact .inl (inv_le_one_of_one_le₀ (le_max_left ..))
    | fin v => exact .inr v.isNonarchimedean)

lemma log_scaled (w : Place K) {s : ℝ} (hs : 0 < s) (x : K) :
    Real.log (scaled w hs x) = Real.log (w.abv x) / den w s := by
  by_cases hx : x = 0
  · simp [hx]
  change Real.log (w.abv x ^ (den w s)⁻¹) = _
  rw [Real.log_rpow (w.abv.pos hx), mul_comm, div_eq_mul_inv]

lemma abv_two (v : NumberField.InfinitePlace K) :
    (Place.inf v).abv ((2 : ℕ) : K) = 2 :=
  (v.map_natCast _).trans (by norm_num)

lemma gap_lower (w : Place K) {s : ℝ} (hs : 0 < s) (x : K)
    (hp : 0 < scaled w hs x) (hx : scaled w hs x < 1) :
    step w / s ≤ -Real.log (scaled w hs x) := by
  have hneg := Real.log_neg hp hx
  rw [log_scaled] at hneg ⊢
  cases w with
  | inf _ => exact div_nonpos_of_nonpos_of_nonneg (le_refl 0) hs.le |>.trans (neg_pos.mpr hneg).le
  | fin v =>
    have hnv : v.abv x ≠ 1 := by
      intro e
      rw [Place.abv_fin, e, Real.log_one, zero_div] at hneg
      exact lt_irrefl _ hneg
    have hpos := v.abv.pos ((scaled _ hs).ne_zero_iff.mp hp.ne')
    have h := (ArithmeticLimit.ticks_fin v x).le_abs_log hpos hnv
    change Real.log (v.abv x) / s < 0 at hneg
    have hl : Real.log (v.abv x) ≤ 0 := by
      rw [div_lt_iff₀ hs, zero_mul] at hneg
      exact hneg.le
    rw [abs_of_nonpos hl] at h
    rw [← neg_div]
    exact div_le_div_of_nonneg_right h hs.le

def available (w : Place K) (s : ℝ) : ℝ :=
  match w with
  | .inf _ => Real.log 2 / max 1 s
  | .fin v => step v.place / s

lemma available_pos (w : Place K) {s : ℝ} (hs : 0 < s) : 0 < available w s := by
  cases w with
  | inf _ => exact div_pos (Real.log_pos (by norm_num)) (lt_max_of_lt_right hs)
  | fin v => exact div_pos (step_fin_pos v) hs

lemma available_realized (w : Place K) {s : ℝ} (hs : 0 < s) :
    ∃ x, scaled w hs x = Real.exp (-available w s) := by
  suffices hh : ∃ x, x ≠ 0 ∧ Real.log (w.abv x) / den w s = -available w s by
    obtain ⟨x, hx, he⟩ := hh
    rw [← log_scaled w hs] at he
    exact ⟨x, by rw [← he, Real.exp_log ((scaled w hs).pos hx)]⟩
  cases w with
  | inf v =>
    refine ⟨(((2 : ℕ) : K))⁻¹, by simp, ?_⟩
    rw [map_inv₀, abv_two, Real.log_inv, neg_div]
    rfl
  | fin v =>
    obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow (-1)
    rw [zpow_neg_one] at hx
    have hpos := zero_lt_one.trans v.one_lt_step
    refine ⟨x, v.abv.ne_zero_iff.mp (hx ▸ (inv_pos.mpr hpos).ne'), ?_⟩
    rw [Place.abv_fin, hx, Real.log_inv, neg_div, available, step_eq_log]
    rfl

/-- Absolute value of the completion of the scaled component field. -/
abbrev localNorm (w : Place K) {s : ℝ} (hs : 0 < s) :=
  NormedField.toAbsoluteValue (scaled w hs).Completion

def into (w : Place K) {s : ℝ} (hs : 0 < s) : K →+* (scaled w hs).Completion :=
  UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv (scaled w hs)).symm.toRingHom

theorem into_norm (w : Place K) {s : ℝ} (hs : 0 < s) (x : K) :
    localNorm w hs (into w hs x) = scaled w hs x := by
  change ‖((WithAbs.equiv (scaled w hs)).symm x : (scaled w hs).Completion)‖ = _
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs]
  rfl

theorem local_lower (w : Place K) {s : ℝ} (hs : 0 < s)
    (x : (scaled w hs).Completion) (hp : 0 < ‖x‖) (hx : ‖x‖ < 1) :
    step w / s ≤ -Real.log ‖x‖ := by
  have h : ENNReal.ofReal (step w / s) ≤ gamma (scaled w hs).Completion := by
    refine le_gamma_of_dense UniformSpace.Completion.denseRange_coe ?_
    intro y hy hy'
    simp only [UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs] at hy hy' ⊢
    exact ENNReal.ofReal_le_ofReal (gap_lower w hs _ hy hy')
  exact (ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr (Real.log_nonpos hp.le hx.le))).mp
    (h.trans (gamma_le hp hx))

section Product

variable {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (w : ∀ i, Place (F i)) {s : I → ℝ} (hs : ∀ i, 0 < s i) (u : Ultrafilter I)

/-- The normed components of the bounded product, *after* local completion. -/
abbrev family := fun i => localNorm (w i) (hs i)

abbrev fibreField := Bounded.H (family w hs) u

def Shrink : Prop :=
  Tendsto (fun i => Real.log ((w i).abv ((2 : ℕ) : F i)) / s i) u (𝓝 0)

include hs in
lemma den_eventually (h : Shrink w (s := s) u) : ∀ᶠ i in u, den (w i) (s i) = s i := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [h.eventually (ge_mem_nhds hp)] with i hi
  cases he : w i with
  | fin _ => rfl
  | inf v =>
    rw [he, abv_two, div_le_iff₀ (hs i)] at hi
    exact max_eq_right ((mul_le_mul_iff_right₀ hp).mp ((mul_one _).trans_le hi))

theorem placeMesh (h : Shrink w (s := s) u) :
    Bounded.Mesh (family w hs) u (fun i => step (w i) / s i)
      (fun i => available (w i) (s i)) where
  nonneg i := div_nonneg (step_nonneg _) (hs i).le
  lower i := local_lower (w i) (hs i)
  pos i := available_pos (w i) (hs i)
  realize i := by
    obtain ⟨x,hx⟩ := available_realized (w i) (hs i)
    exact ⟨into (w i) (hs i) x, (into_norm _ _ _).trans hx⟩
  error := by
    have he : Tendsto (fun i => |Real.log ((w i).abv ((2 : ℕ) : F i)) / s i|) u (𝓝 0) :=
      by simpa only [abs_zero] using (show Tendsto _ _ _ from h).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · refine .of_forall fun i => ?_
      cases w i with
      | fin _ => exact sub_nonneg.mpr le_rfl
      | inf v => exact sub_nonneg.mpr (by
          rw [show step (.inf v) = 0 from rfl, zero_div]
          exact (available_pos _ (hs i)).le)
    · filter_upwards [den_eventually w hs u h] with i hi
      cases hw : w i with
      | fin _ => exact (sub_nonpos.mpr le_rfl).trans (abs_nonneg _)
      | inf v =>
        rw [hw] at hi
        change max 1 (s i) = _ at hi
        rw [available, hi, abv_two, show step (.inf v) = 0 from rfl, zero_div, sub_zero]
        exact le_abs_self _

/-- The scaled place step is computed by the full local field, including at
spots where the embedded countable field has a smaller value group. -/
theorem step_limit (h : Shrink w (s := s) u) :
    Tendsto (fun i => ENNReal.ofReal (step (w i) / s i)) u
      (𝓝 (gamma (fibreField w hs u))) :=
  Bounded.gamma_limit (placeMesh w hs u h)

theorem step_continuous {S : Set (Ultrafilter I)} (h : ∀ u ∈ S, Shrink w (s := s) u) :
    ContinuousOn (fun u => gamma (fibreField w hs u)) S :=
  Bounded.gamma_continuous (fun u hu => placeMesh w hs u (h u hu))

end Product
end Places
end VojtaGVF
