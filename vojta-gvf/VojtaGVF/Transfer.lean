module

public import VojtaGVF.Places
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF

section Cost
open Filter Topology MeasureTheory
/-!
The local terms of (2.9) and (9.4). Logarithmic coordinates count both
zero and infinity. Their union is charged once, even at an intersection.
-/
variable {D : Type} [Fintype D]

/-- Maximum of the absolute logarithms. The empty chart has cost zero. -/
def amplitude (l : D → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Option D => i.elim 0 (fun j => |l j|)

lemma amplitude_nonneg (l : D → ℝ) : 0 ≤ amplitude l :=
  Finset.le_sup' (fun i : Option D => i.elim 0 (fun j => |l j|)) (Finset.mem_univ none)

lemma le_amplitude (l : D → ℝ) (j : D) : |l j| ≤ amplitude l :=
  Finset.le_sup' (fun i : Option D => i.elim 0 (fun j => |l j|)) (Finset.mem_univ (some j))

lemma amplitude_le_sum (l : D → ℝ) : amplitude l ≤ ∑ j, |l j| := by
  refine Finset.sup'_le _ _ ?_
  rintro (_|j) _
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · exact Finset.single_le_sum (f := fun a => |l a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

lemma amplitude_div (l : D → ℝ) {s : ℝ} (hs : 0 < s) :
    amplitude l / s = amplitude (fun j => l j / s) := by
  unfold amplitude
  rw [Finset.sup'_div₀ hs.le]
  congr 1
  funext i
  cases i <;> simp [abs_div, abs_of_pos hs]

lemma amplitude_limit {I : Type} {u : Filter I} {f : I → D → ℝ} {l : D → ℝ}
    (h : ∀ j, Tendsto (fun i => f i j) u (𝓝 (l j))) :
    Tendsto (fun i => amplitude (f i)) u (𝓝 (amplitude l)) := by
  refine Tendsto.finset_sup'_nhds_apply (f := fun j : Option D => fun i =>
    j.elim 0 (fun k => |f i k|)) _ ?_
  rintro (_|j) _
  · exact tendsto_const_nhds
  · exact (h j).abs

section Stage
variable {K : Type} [Field K] [NumberField K]

lemma ticks (w : Place K) (x : K) : ArithmeticLimit.Ticks (step w) (w.abv x) := by
  cases w with
  | inf _ => exact fun h => (lt_irrefl _ h).elim
  | fin v => exact ArithmeticLimit.ticks_fin v x

/-- Finite-stage identity, before passing to a limit. -/
theorem penalty_eq_min (w : Place K) (x : D → K) (h : ∀ j, x j ≠ 0) :
    penalty w x = min (amplitude (fun j => Real.log (w.abv (x j)))) (step w) := by
  classical
  by_cases hunit : ∀ j, w.abv (x j) = 1
  · rw [penalty_of_unit hunit]
    have hzero : amplitude (fun j => Real.log (w.abv (x j))) ≤ 0 :=
      (amplitude_le_sum _).trans (by simp [hunit])
    rw [min_eq_left (hzero.trans (step_nonneg w))]
    exact le_antisymm (amplitude_nonneg _) hzero
  · rw [penalty_of_nonunit hunit]
    obtain ⟨j,hj⟩ := not_forall.mp hunit
    exact (min_eq_right (((ticks w _).le_abs_log (w.abv.pos (h j)) hj).trans
      (le_amplitude (fun j => Real.log (w.abv (x j))) j))).symm

/-- The coefficient e−1, with value zero at infinity. -/
def excess : Place K → ℕ
  | .inf _ => 0
  | .fin v => v.e - 1

lemma ram_eq (w : Place K) : ram w = excess w * step w := by
  cases w with
  | inf _ => simp [excess, ram]
  | fin _ => rfl

lemma excess_le (w : Place K) : excess w ≤ Module.finrank ℚ K := by
  refine le_trans ?_ w.deg_le_finrank
  cases w with
  | inf _ => exact Nat.zero_le _
  | fin v => exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right v.e v.f_pos)

end Stage

/-- An ultrafilter fixes each finite choice, e.g. of a chart or an index. -/
theorem stable_value {I A : Type} [Finite A] (u : Ultrafilter I) (f : I → A) :
    ∃ a, ∀ᶠ i in u, f i = a :=
  Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)

section Limit

variable {I : Type} {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {w : ∀ i, Place (F i)} {s : I → ℝ} {u : Ultrafilter I}

lemma stable_excess (u : Ultrafilter I) (w : ∀ i, Place (F i))
    (h : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r) :
    ∃ k : ℕ, ∀ᶠ i in u, excess (w i) = k := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨k, hk⟩ := stable_value u (fun i =>
    (⟨excess (w i), Nat.lt_succ_of_le ((excess_le _).trans (hr i))⟩ : Fin (r+1)))
  exact ⟨k.val, hk.mono fun _ he => congrArg Fin.val he⟩

theorem penalty_of_limit (hs : ∀ i, 0 < s i) {g : ℝ≥0∞}
    (h : Tendsto (fun i => ENNReal.ofReal (step (w i) / s i)) u (𝓝 g))
    {x : ∀ i, D → F i} (hn : ∀ᶠ i in u, ∀ j, x i j ≠ 0)
    {l : D → ℝ} (hl : ∀ j, Tendsto (fun i => Real.log ((w i).abv (x i j)) / s i) u (𝓝 (l j))) :
    Tendsto (fun i => penalty (w i) (x i) / s i) u
      (𝓝 (cutoff (amplitude l) g)) := by
  refine (tendsto_cutoff (amplitude_limit (f := fun i j =>
    Real.log ((w i).abv (x i j)) / s i) hl) h).congr' ?_
  filter_upwards [hn] with i hi
  rw [penalty_eq_min _ _ hi, cutoff_ofReal (amplitude_nonneg _)
    (div_nonneg (step_nonneg _) (hs i).le), ← amplitude_div _ (hs i),
    min_div_div_right (hs i).le]

theorem penalty_limit (hs : ∀ i, 0 < s i) (h : Places.Shrink w (s := s) u)
    {x : ∀ i, D → F i} (hn : ∀ᶠ i in u, ∀ j, x i j ≠ 0)
    {l : D → ℝ} (hl : ∀ j, Tendsto (fun i => Real.log ((w i).abv (x i j)) / s i) u (𝓝 (l j))) :
    Tendsto (fun i => penalty (w i) (x i) / s i) u
      (𝓝 (cutoff (amplitude l) (gamma (Places.fibreField w hs u)))) :=
  penalty_of_limit hs (Places.step_limit w hs u h) hn hl

theorem ram_limit (hs : ∀ i, 0 < s i) (h : Places.Shrink w (s := s) u)
    {k : ℕ} (hk : ∀ᶠ i in u, excess (w i) = k) :
    Tendsto (fun i => ENNReal.ofReal (ram (w i) / s i)) u
      (𝓝 (k * gamma (Places.fibreField w hs u))) := by
  refine (ENNReal.Tendsto.const_mul (Places.step_limit w hs u h)
    (Or.inr (ENNReal.natCast_ne_top k))).congr' ?_
  filter_upwards [hk] with i hi
  rw [ram_eq, hi, mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end Limit

end Cost

section Transfer
open Filter Topology
variable {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ}

/-- Triviality of 2 in the limiting GVF makes the archimedean exponents shrink. -/
theorem shrink {φ : K →+* Ultrafield u F} (L : ArithmeticLimit u H F φ) (v : L.V) :
    Places.Shrink (fun z : Σ i, Place (F i) => z.2) (s := L.scl) (L.spot v) := by
  have ht := L.val_lim v (x := ((2 : ℕ) : K)) (X := fun i => ((2 : ℕ) : F i))
    (by rw [map_natCast, ← map_natCast Ultrafield.mk]; rfl)
  rw [L.trivial_nat v 2 (by decide), Real.log_one] at ht
  exact ht

end Transfer

end VojtaGVF
