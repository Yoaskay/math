module

public import VojtaGVF.IntegerGain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
Close (P1) without assuming the marked-line theorem. Unimodular completion
costs only small coefficients. This gives a second proof of Theorem 3.1.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Marked
open Pairs Sequences Rounding

section Completion
variable {I ι : Type} {J : I → Type} {E : ℕ} {u : Ultrafilter ι} {H : ι → ℝ}
  {P : ι → Marks ℚ J} {X : ι → I → ℚ}

namespace Pairs.Frame

theorem pull_coprime (U : Frame) (p : ℚ × ℚ) :
    IsCoprime (U.pull p).1 (U.pull p).2 := by
  have h : IsCoprime (primitive p).1 (primitive p).2 := by
    by_cases he : p = 0
    · simp [he,primitive,isCoprime_one_left]
    exact (primitive_spec he).1
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a * U.a + b * U.b, a * U.c + b * U.d, ?_⟩
  unfold pull
  dsimp only
  linear_combination (a*(primitive p).1 + b*(primitive p).2) * U.det + hab

private lemma tiny_complement (hh : Tendsto H u atTop) {a b : ι → ℤ}
    (ha : Tiny u H (fun n => (a n : ℚ))) (hb : ∀ n, |b n| ≤ |a n|+1) :
    Tiny u H (fun n => (b n : ℚ)) := by
  have ht := (hh.const_div_atTop (Real.log 2)).add ha
  rw [zero_add] at ht
  apply tiny_bound hh ht
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
  rw [← add_div, height_intCast, height_intCast, ← Real.log_mul (by norm_num) (by positivity)]
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hn.le
  have he : ‖b n‖ ≤ ‖a n‖ + 1 := by
    simp only [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast hb n
  exact max_le (by linarith [le_max_left (1 : ℝ) ‖a n‖])
    (by linarith [le_max_left (1 : ℝ) ‖a n‖, le_max_right (1 : ℝ) ‖a n‖])

def pair : (I ⊕ I) ≃ Fin 2 × I where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by rintro (i|i) <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases i <;> simp

def matrix (U : Frame) : Matrix (Fin 2) (Fin 2) ℤ := !![U.a, U.b; U.c, U.d]

def blocks [DecidableEq I] (U : I → Frame) : Matrix (I ⊕ I) (I ⊕ I) ℤ :=
  (Matrix.blockDiagonal (matrix ∘ U)).submatrix pair pair

theorem det_blocks [Fintype I] [DecidableEq I] (U : I → Frame) : (blocks U).det = 1 := by
  rw [blocks, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  exact Finset.prod_eq_one fun i _ => by rw [Matrix.det_fin_two]; exact (U i).det

lemma first [Fintype I] [DecidableEq I] (U : I → Frame) (z : I ⊕ I → ℤ) (i : I) :
    (blocks U).mulVec z (.inl i) = (U i).a * z (.inl i) + (U i).b * z (.inr i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [blocks, Matrix.blockDiagonal_apply, pair, matrix, ite_mul]

/-- Complete each primitive row by a second small row, independently
at each stage. The determinant is exactly one, including at bad primes. -/
theorem complete (hh : Tendsto H u atTop) (m : ι → I → ℤ × ℤ)
    (hc : ∀ n i, IsCoprime (m n i).1 (m n i).2)
    (ht : ∀ i b, Tiny u H (fun n => ((coeff (m n i) b : ℤ) : ℚ))) [DecidableEq I] :
    ∃ U : ι → I → Frame, (∀ n i, (U n i).a = (m n i).1 ∧ (U n i).b = (m n i).2) ∧
      ∀ i j, Tiny u H (fun n => ((blocks (U n) i j : ℤ) : ℚ)) := by
  choose c d he h1 h2 using fun n i => bezout (hc n i)
  let U (n : ι) (i : I) : Frame := ⟨_,_,_,_,he n i⟩
  have h (i : I) (a b : Fin 2) : Tiny u H (fun n => ((matrix (U n i) a b : ℤ) : ℚ)) := by
    fin_cases a <;> fin_cases b
    · exact ht i true
    · exact ht i false
    · exact tiny_complement hh (a := fun n => (m n i).1) (b := fun n => c n i)
        (ht i true) (fun n => h1 n i)
    · exact tiny_complement hh (a := fun n => (m n i).2) (b := fun n => d n i)
        (ht i false) (fun n => h2 n i)
  refine ⟨U,fun _ _ => ⟨rfl,rfl⟩,fun i j => ?_⟩
  simp only [blocks, Matrix.submatrix_apply, Matrix.blockDiagonal_apply, Function.comp_apply]
  by_cases hij : (pair i).2 = (pair j).2
  · simp only [hij, ↓reduceIte]
    exact h _ _ _
  · simp only [hij, ↓reduceIte, Int.cast_zero]
    exact hh.const_div_atTop (height (0 : ℚ))

end Pairs.Frame

variable [Fintype I] [∀ i, Fintype (J i)]

/-- The inequality in (P1) cannot be strict in the proposed direction. -/
theorem Preparation.Valid.gain_nonpos {hh : Tendsto H u atTop} {C : Preparation ι J E}
    (h : C.Valid hh P X) : C.gain ≤ 0 := by
  choose U he ht using fun b : Key J E => Frame.complete hh (fun n => C.M P n b)
    (fun _ _ => Frame.pull_coprime ..) (h.small b)
  apply sub_nonpos.mpr
  refine IntegerGain.obstruction (g := C.g) hh h.independent (fun j => (h.entries j).2)
    (fun b => (h.factors b).2) (fun b n => Frame.blocks (U b n))
    (fun b n => Frame.det_blocks _) ht degree ?_
  filter_upwards [h.stages] with n hn
  refine ⟨hn.2.1, hn.2.2.1, fun b => ?_⟩
  rw [IntegerGain.product, Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_left
  rw [degree, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [Frame.first, (he b n i).1, (he b n i).2]
  exact hn.2.2.2 b i

end Completion

variable {ι I : Type} {J : I → Type} [Fintype I] [Nonempty I]
  [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {P : ι → Marks ℚ J} {X : ι → I → ℚ}

/-- Theorem 3.1 via the spectral excess and (P1). The only arithmetic
inequality needed after the preparation is the relative chart selection
bound applied to the completed integral changes of coordinates. -/
theorem joint_by_preparation (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n)) :
    JointBound u H P X := by
  have hr := regular_of_independent hh hy ht hm
  obtain ⟨K,_,_,φ,A,m,y,hp,hx⟩ := realize_marks hh hb ht
  have he : ∀ i, Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => X n i) = φ (y i) := hx
  have hn (i) : y i ≠ 0 := fun h => hy.ne_zero i ((hx i).trans (by rw [h, map_zero]))
  have hi (i) := (Joint.numberHeight A.asLimit (he i)).2
  have hc := (unionIntegral A.asLimit (regular_lift hr hp hx) hn hp he).2
  refine ⟨hr,_,_,hi,hc,?_⟩
  by_contra! bad
  obtain ⟨_,C,hC,hg⟩ := (P1 hh hb hy ht hm hi hc bad).exists
  exact (sub_pos.mpr hg).not_ge hC.gain_nonpos

end VojtaGVF.Marked
