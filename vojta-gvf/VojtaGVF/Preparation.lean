module

public import VojtaGVF.IntegralPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
§12.1, (P1). Transfer of the counting deficit to the integer problem.
The quantitative version is unconditional on the sign of the deficit.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Marked
open Sequences Adelic Distribution Pairs Rounding

variable {ι I : Type} {J : I → Type} [Fintype I] [∀ i, Fintype (J i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {P : ι → Marks ℚ J} {X : ι → I → ℚ}

/-- The ordinary integer data and their real weights. -/
structure Preparation (ι : Type) {I : Type} (J : I → Type) (E : ℕ) where
  U : ι → I → Frame
  t : ι → I → ℕ
  g : ι → Key J E → ℕ
  w : I ⊕ I → ℝ
  v : Key J E → ℝ

namespace Preparation
variable {E : ℕ} (C : Preparation ι J E)

def z (X : ι → I → ℚ) := scaled X C.U C.t

def M (P : ι → Marks ℚ J) (n : ι) (k : Key J E) (i : I) : ℤ × ℤ :=
  (C.U n i).pull (P n i (k.1 i))

def gain := (∑ k, ((degree k : ℝ) - 1) * C.v k) - ∑ j, C.w j

structure Valid (hh : Tendsto H u atTop) (P : ι → Marks ℚ J) (X : ι → I → ℚ) : Prop where
  independent : AlgebraicIndependent (k hh) (germs u (C.z X))
  small : ∀ k i b, Tiny u H (fun n => ((coeff (C.M P n k i) b : ℤ) : ℚ))
  entries : ∀ j, 0 ≤ C.w j ∧ Tendsto (fun n => Real.log ‖C.z X n j‖ / H n) u (𝓝 (C.w j))
  factors : ∀ k, 0 ≤ C.v k ∧ Tendsto (fun n => Real.log (C.g n k) / H n) u (𝓝 (C.v k))
  stages : ∀ᶠ n in u, (∀ j, C.z X n j ≠ 0) ∧ (∀ k, 0 < C.g n k) ∧
    Pairwise (fun k l => Nat.Coprime (C.g n k) (C.g n l)) ∧
    ∀ k i, (C.g n k : ℤ) ^ (k.2 i).val ∣
      (C.M P n k i).1 * C.z X n (.inl i) + (C.M P n k i).2 * C.z X n (.inr i)

end Preparation

/-- Verify eventual avoidance without invoking the counting inequality. -/
theorem regular_of_independent [∀ i, Nonempty (J i)] (hh : Tendsto H u atTop)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n)) :
    ∀ᶠ n in u, Regular (P n) (X n) := by
  let a (i) (j) (b) : k hh := ⟨Ultrafield.mk (fun n => coeff (P n i j) b),mk_mem_small.mpr (ht i j b)⟩
  let m : Marks (k hh) J := fun i j => (a i j true,a i j false)
  have hp : Represents (RingHom.id (Q u)) m P := fun i j b => by cases b <;> rfl
  exact regular_stages ((hp.separated hm).regular hy) hp (fun _ => rfl)

lemma coordinate_weights (hh : Tendsto H u atTop) {η b : ℝ}
    (ht : ∀ i j a, Tiny u H (fun n => coeff (P n i j) a))
    (hb : Tendsto (fun n => baseCost (P n) (X n) / H n) u (𝓝 b))
    {z : ι → I ⊕ I → ℤ}
    (hz : ∀ᶠ n in u, (∀ j, z n j ≠ 0) ∧ logSum (z n) ≤ baseCost (P n) (X n) +
      2 * Fintype.card I * η * H n + error (P n)) :
    ∃ w : I ⊕ I → ℝ,
      (∀ j, 0 ≤ w j ∧ Tendsto (fun n => Real.log ‖z n j‖ / H n) u (𝓝 (w j))) ∧
      (∑ j, w j) ≤ b + 2 * Fintype.card I * η := by
  let c := 2 * (Fintype.card I : ℝ) * η
  have hc : Tendsto (fun n => (baseCost (P n) (X n) + c * H n + error (P n)) / H n) u
      (𝓝 (b + c)) := by
    have hl := (hb.add_const c).add (error_small hh ht)
    rw [add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
    rw [add_div,add_div,mul_div_cancel_right₀ _ hn.ne']
  apply compact_budget hh hc
  filter_upwards [hz] with n h
  refine ⟨fun j => Real.log_nonneg ?_,h.2⟩
  rw [Int.norm_eq_abs,← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (h.1 j)

variable [Nonempty I] [∀ i, Nonempty (J i)]

/-- The counting deficit is a lower bound for the limiting gains, up
to an arbitrary scaling loss. This works for either sign of the deficit. -/
theorem prepare (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n))
    {h : I → ℝ} {r : ℝ} (hi : ∀ i, Tendsto (fun n => height (X n i) / H n) u (𝓝 (h i)))
    (hr : Tendsto (fun n => radical (P n) (X n) / H n) u (𝓝 r))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ E : ℕ in atTop, ∃ C : Preparation ι J E, C.Valid hh P X ∧
      weighted J h - r - (2 * Fintype.card I + 1) * η < C.gain := by
  have hreg := regular_of_independent hh hy ht hm
  obtain ⟨K,_,_,φ,A,m,y,hp,hx⟩ := realize_marks hh hb ht
  have h0 := regular_lift hreg hp hx
  let d := ∫ v, (∑ i, density A m y i v) - once A m y v ∂A.D.μ
  have hd := (excess_integral A h0 hp hx hy.ne_zero).2
  have hdef := deficit_limit hh hb ht hm hreg hy.ne_zero hi hr
  have hbase : Tendsto (fun n => baseCost (P n) (X n) / H n) u (𝓝 (d - (weighted J h - r))) :=
    (hd.sub hdef).congr fun n => by rw [← sub_div, sub_sub_cancel]; rfl
  obtain ⟨U,t,hU,hind,hs⟩ := Pairs.rescale hh hη hy ht hreg
  obtain ⟨w,hw,hcost⟩ := coordinate_weights (z := scaled X U t) (η := η) hh ht hbase
    (hs.mono fun _ hn => ⟨hn.1,hn.2.2⟩)
  have ht' := Rounding.transfer A h0 hp hx hy.ne_zero (show d - η < d from sub_lt_self d hη)
  filter_upwards [ht'] with E hE
  obtain ⟨g,v,hg,hv,_,hl⟩ := hE
  let C : Preparation ι J E := ⟨U,t,g,w,v⟩
  refine ⟨C,⟨hind,fun k i b => pull_small hh ht hU i (k.1 i) b,hw,hv,?_⟩,?_⟩
  · filter_upwards [hs,hg] with n hn hgn
    refine ⟨hn.1,hgn.1,hgn.2.1,fun k i => ?_⟩
    change (g n k : ℤ) ^ (k.2 i).val ∣
      ((U n i).pull (P n i (k.1 i))).1 * (t n i * (U n i).left (X n i)) +
      ((U n i).pull (P n i (k.1 i))).2 * (t n i * (U n i).right (X n i))
    rw [Frame.evaluate]
    exact dvd_mul_of_dvd_right (hgn.2.2 k i) _
  dsimp only [Preparation.gain,C]
  linarith only [hl,hcost]

/-- The two conclusions in (P1). The first is the divisibility clause
of Valid.stages. The second is strict positivity of the real gain. -/
theorem P1 (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n))
    {h : I → ℝ} {r : ℝ} (hi : ∀ i, Tendsto (fun n => height (X n i) / H n) u (𝓝 (h i)))
    (hr : Tendsto (fun n => radical (P n) (X n) / H n) u (𝓝 r))
    (hgap : r < weighted J h) :
    ∀ᶠ E : ℕ in atTop, ∃ C : Preparation ι J E, C.Valid hh P X ∧
      (∑ j, C.w j) < ∑ k, ((degree k : ℝ) - 1) * C.v k := by
  let d := 2 * (Fintype.card I : ℝ) + 1
  have h0 : 0 < d := by unfold d; positivity
  have hη := div_pos (sub_pos.mpr hgap) h0
  filter_upwards [prepare hh hb hy ht hm hi hr hη] with E hE
  obtain ⟨C,hC,h⟩ := hE
  refine ⟨C,hC,sub_pos.mp ?_⟩
  rwa [mul_div_cancel₀ _ h0.ne',sub_self] at h

end VojtaGVF.Marked
