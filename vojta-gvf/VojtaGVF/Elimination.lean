module

public import VojtaGVF.Words
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import all OAI.NumberTheory.Vojta.Unbounded.Switch.MonicReduction
import OAI.NumberTheory.Vojta.Unbounded.Switch.VerticalPivot
import all OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
import OAI.NumberTheory.Transcendence.Shared.LinearNormalization
import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation
import Mathlib.RingTheory.Adjoin.Basic

/-!
§5, reduction to words with coefficients in M. We adapt the eliminations
of OAI Switch.MonicReduction and Switch.IntegralForms, reusing the
absolute dlog isometry, linear normalization and vertical pivot.
The valuation may be nontrivial on M. Apply the isometry over ℚ before
projecting differentials to M. Leading coefficients disappear only after
that projection.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
open OAI.NumberTheory.Transcendence.Shared.LinearNormalization
open KaehlerDifferential

namespace VojtaGVF.Bonus
namespace Eliminate
variable {I M K : Type} [Field M] [Field K] [Algebra M K] [CharZero K] [CharZero M]

abbrev proj (M : Type) [Field M] [CharZero M] [Algebra M K] (O : ValuationSubring K) :=
  (KaehlerDifferential.map ℚ M K K).restrictScalars O

lemma proj_log (O : ValuationSubring K) (a : K) : proj M O (dlog ℚ a) = dlog M a := by
  simp only [proj,LinearMap.restrictScalars_apply,dlog,map_smul,map_D]
  rfl

def base (M : Type) [Field M] [Algebra M K] (s : Set K) :=
  Set.range (algebraMap M K) ∪ s

lemma tower (s : Set K) :
    Algebra.adjoin ℚ (base M s) = (Algebra.adjoin M s).restrictScalars ℚ := by
  simpa only [base,Set.image_univ] using
    (Algebra.adjoin_eq_adjoin_union ℚ Set.univ s (Algebra.adjoin_univ ℚ M)).symm

section Polynomials
open MvPolynomial

/-- Reduce through M(x) without presuming that O contains M. -/
private lemma to_poly (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ω : Ω[K⁄ℚ]) (hi : ω ∈ logLattice ℚ O)
    (h : ω ∈ dSpan ℚ (base M (Set.range x))) :
    proj M O ω ∈ Submodule.span O
      ((fun p : MvPolynomial I M => dlog M (aeval x p)) '' {p | p ≠ 0}) := by
  let E := IntermediateField.adjoin M (Set.range x)
  have he : Set.range (fun z => dlog ℚ (algebraMap E K z)) = dlog ℚ '' (E : Set K) := by
    change Set.range (dlog ℚ ∘ (Subtype.val : ↥(E : Set K) → K)) = _
    rw [Set.range_comp,Subtype.range_coe]
  have hv : base M (Set.range x) ⊆ (E : Set K) := by
    rintro a (⟨z,rfl⟩|ha)
    · exact E.algebraMap_mem z
    exact IntermediateField.subset_adjoin M _ ha
  have hw := dlogIsometry.restrict ℚ E O hQ ω hi
    (by rw [he,span_dlog_eq]; exact dSpan_mono hv h)
  rw [he] at hw
  refine Submodule.span_le.mpr ?_ (Submodule.apply_mem_span_image_of_mem_span (proj M O) hw)
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  rw [proj_log]
  by_cases h₀ : z = 0
  · rw [h₀,dlog_zero]; exact zero_mem _
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_range_iff M x z).mp hz
  obtain ⟨hp,hq⟩ := div_ne_zero_iff.mp h₀
  rw [dlog_div _ hp hq]
  exact sub_mem (Submodule.subset_span ⟨p,ne_zero_of_map hp,rfl⟩)
    (Submodule.subset_span ⟨q,ne_zero_of_map hq,rfl⟩)

private lemma direction (i : I) (P : Finset (MvPolynomial I M)) (hP : ∀ p ∈ P, p ≠ 0) :
    ∃ v : I → M, v i = 1 ∧
      ∀ p ∈ P, eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  have h := mul_ne_zero (X_ne_zero i) (Finset.prod_ne_zero_iff.mpr
      (fun p hp => topComponent_ne_zero (hP p hp)))
  obtain ⟨v,hv⟩ := exists_base_nonzero M h
  set w := algebraMap M M ∘ v
  rw [map_mul,eval_X,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hv
  refine ⟨(w i)⁻¹ • w,inv_mul_cancel₀ hv.1,fun p hp => ?_⟩
  rw [OAI.NumberTheory.ABC.Curve.eval_smul (homogeneousComponent_isHomogeneous _ _)]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv.1)) (hv.2 p hp)

end Polynomials

open Polynomial
omit [CharZero M] [CharZero K] in
private lemma along (B : Subalgebra M K)
    (p : MvPolynomial I M) (w : I → B) (v : I → M) (x : I → K) (t : K)
    (h : ∀ j, algebraMap B K (w j) + algebraMap M K (v j) * t = x j) :
    aeval t (line p w v) = MvPolynomial.aeval x p := by
  let f : B[X] →ₐ[M] K := (aeval t).restrictScalars M
  change f (line p w v) = _
  have e : (fun j => f (C (w j) + C (algebraMap M B (v j)) * X)) = x := by
    funext j
    simpa only [f,AlgHom.restrictScalars_apply,map_add,map_mul,aeval_C,aeval_X,
      ← IsScalarTower.algebraMap_apply M B K] using h j
  rw [line,MvPolynomial.comp_aeval_apply,e]

omit [CharZero M] [CharZero K] in
private lemma as_monic (B : Subalgebra M K) (p : MvPolynomial I M)
    (x : I → K) (v : I → M) (t : K)
    (hw : ∀ j, x j - algebraMap M K (v j) * t ∈ B)
    (htop : MvPolynomial.eval v
      (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0) :
    ∃ q : K[X], (q.Monic ∧ ∀ n, q.coeff n ∈ B) ∧
      dlog M (MvPolynomial.aeval x p) = dlog M (q.eval t) := by
  let w : I → B := fun j => ⟨_,hw j⟩
  set c := MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)
  let q := C (algebraMap M B c⁻¹) * line p w v
  refine ⟨q.map (algebraMap B K),⟨Monic.map _ ?_,fun n => ?_⟩,?_⟩
  · have hd := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_line_le p w v) (by
      rw [coeff_line_totalDegree]; exact (_root_.map_ne_zero _).mpr htop)
    rw [Monic,leadingCoeff_mul,leadingCoeff_C,leadingCoeff,hd,
      coeff_line_totalDegree,← map_mul,inv_mul_cancel₀ htop,map_one]
  · rw [coeff_map]; exact (q.coeff n).property
  · rw [eval_map_algebraMap]
    unfold q
    rw [map_mul,aeval_C,along B p w v x t (fun _ => sub_add_cancel _ _),
      ← IsScalarTower.algebraMap_apply]
    by_cases h : MvPolynomial.aeval x p = 0
    · rw [h,mul_zero]
    rw [dlog_mul M ((_root_.map_ne_zero _).mpr (inv_ne_zero htop)) h]
    simp only [dlog,Derivation.map_algebraMap,smul_zero,zero_add]

variable [DecidableEq I]
def shift (x : I → K) (i : I) (s : Finset I) (c : I → M) : I → K :=
  fun j => if j ∈ s then x j - algebraMap M K (c j) * x i else x j

omit [CharZero M] in
private lemma shift_word [Fintype I] {x : I → K} (hx : IsTranscendenceBasis M x)
    (i : I) (s : Finset I) (hi : i ∉ s) (c : I → M) :
    Word M 2 x (shift x i s c) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show shift x i ∅ c = x by funext j; simp [shift]]
    exact .refl x
  | @insert j s hj ih =>
    simp only [Finset.mem_insert,not_or] at hi
    let z := shift x i s c
    have h : -(algebraMap M K (c j) * z i) ∈ rest M z j :=
      neg_mem (mul_mem ((rest M z j).algebraMap_mem _) (Algebra.subset_adjoin ⟨i,hi.1,rfl⟩))
    have e : shift x i (insert j s) c =
        Function.update z j (z j + -(algebraMap M K (c j) * z i)) := by
      funext k
      by_cases hk : k = j
      · simp [hk,z,shift,hj,hi.2,sub_eq_add_neg]
      simp [z,shift,hk]
    rw [e]
    exact (ih hi.2).trans (Word.shear ((ih hi.2).basis hx) h)

private lemma reduce (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (i : I) (s : Finset I) (hi : i ∉ s)
    (T : Finset Ω[K⁄ℚ]) (hint : (T : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O)
    (hhor : (T : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ (base M (x '' (↑(insert i s) : Set I)))) :
    ∃ (c : I → M) (Q : Finset K[X]),
      let z := shift x i s c
      (∀ q ∈ Q, q.Monic ∧ ∀ n, q.coeff n ∈ Algebra.adjoin M (z '' (s : Set I))) ∧
      ∀ ω ∈ T, proj M O ω ∈ Submodule.span O
        ((fun q : K[X] => dlog M (q.eval (z i))) '' (Q : Set K[X])) := by
  classical
  let A := insert i s
  let x₀ := x ∘ (Subtype.val : A → I)
  have e : Set.range x₀ = x '' (A : Set I) := by
    rw [Set.range_comp,Subtype.range_coe]
  let T' := T.image (proj M O)
  obtain ⟨P,hP,hspan⟩ := finite_span (R := ↥O) (T := T')
    (f := fun p : MvPolynomial A M => dlog M (MvPolynomial.aeval x₀ p))
    (φ := fun p => p ≠ 0) (by
      intro ω hω
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hω
      exact to_poly O hQ x₀ _ (hint hw) (by rw [e]; exact hhor hw))
  obtain ⟨v,hv,ht⟩ := direction (⟨i,Finset.mem_insert_self ..⟩ : A) P hP
  let c (j : I) := if h : j ∈ A then v ⟨j,h⟩ else 0
  have ec (j : A) : c j = v j := dite_eq_left j.property
  have hc : c i = 1 := (ec ⟨i,Finset.mem_insert_self ..⟩).trans hv
  let z := shift x i s c
  let B := Algebra.adjoin M (z '' (s : Set I))
  have hw (j : A) : x₀ j - algebraMap M K (v j) * z i ∈ B := by
    rw [← ec,show z i = x i from ite_eq_right hi]
    change x j - _ * x i ∈ B
    rcases Finset.mem_insert.mp j.2 with h|h
    · rw [h,hc,map_one,one_mul,sub_self]; exact zero_mem _
    exact Algebra.subset_adjoin ⟨j,h,ite_eq_left h⟩
  choose q hq eq using fun p hp => as_monic B p x₀ v (z i) hw (ht p hp)
  refine ⟨c,P.attach.image (fun p : P => q p.val p.property),?_,?_⟩
  · intro r hr
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
    exact hq p.val p.property
  intro ω hω
  refine Submodule.span_le.mpr ?_ (hspan (Finset.mem_image_of_mem _ hω))
  rintro _ ⟨p,hp,rfl⟩
  change dlog M (MvPolynomial.aeval x₀ p) ∈ _
  rw [eq p hp]
  exact Submodule.subset_span ⟨_,Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨p,hp⟩),rfl⟩

variable [Fintype I]

/-- Eliminate one variable at a time. The pivot is selected before
projecting. Horizontal forms are still absolute integral forms, and the
differentials of coefficients survive down to the zero-variable case. -/
theorem capture (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (u : Finset I) (x : I → K) (hx : IsTranscendenceBasis M x)
    (T : Finset Ω[K⁄ℚ]) (hint : (T : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O)
    (hhor : (T : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ (base M (x '' (u : Set I)))) :
    ∃ (y : I → K) (n : ℕ), Word M n x y ∧ (∀ j ∉ u, y j = x j) ∧
      ∀ ω ∈ T, proj M O ω ∈ Submodule.span O (Set.range (dlog M ∘ y)) := by
  induction u using Finset.induction_on generalizing x T with
  | empty =>
    rw [Finset.coe_empty,Set.image_empty,base,Set.union_empty,← ker_relative] at hhor
    refine ⟨x,0,.refl _,fun _ _ => rfl,fun ω hω => ?_⟩
    have he : proj M O ω = 0 := LinearMap.mem_ker.mp (hhor hω)
    rw [he]; exact zero_mem _
  | @insert i s hi ih =>
    obtain ⟨c,Q,hc,hs⟩ := reduce O hQ x i s hi T hint hhor
    let z := shift x i s c
    have h₀ : Word M 2 x z := shift_word hx i s hi c
    have hz := h₀.basis hx
    obtain ⟨p,hm,hp,hcoeff,R,hR,hr,hu⟩ :=
      pivot O (base M (z '' (s : Set I))) (z i) (hz.1.ne_zero i) Q (by
        rw [tower]; exact hc)
    rw [tower] at hcoeff
    let w := Function.update z i (p.eval (z i))
    have hsi : (s : Set I) ⊆ {j | j ≠ i} := by rintro _ h rfl; exact hi h
    have h₁ : Word M (p.natDegree+1) z w := Word.monic hz i p hm hp
      (fun n => Algebra.adjoin_mono (Set.image_mono hsi) (hcoeff n)) (Nat.lt_succ_self _)
    have e : w '' (s : Set I) = z '' (s : Set I) :=
      Set.image_congr (fun _ hj => Function.update_of_ne (hsi hj) _ _)
    obtain ⟨y,n,h₂,hfix,hgen⟩ :=
      ih w (h₁.basis hz) R hR (by rw [e]; exact hr)
    refine ⟨y,2 + p.natDegree + 1 + n,(h₀.mono (by omega)).trans
      ((h₁.mono (by omega)).trans (h₂.mono (by omega))),?_,?_⟩
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [hfix j hj.2]
      simp only [w,Function.update_of_ne hj.1,z,shift,ite_eq_right hj.2]
    let L := Submodule.span O (Set.range (dlog M ∘ y))
    have hi' : y i = p.eval (z i) := (hfix i hi).trans (Function.update_self ..)
    have hf : dlog ℚ (p.eval (z i)) ∈ L.comap (proj M O) := by
      rw [Submodule.mem_comap,proj_log,← hi']
      exact Submodule.subset_span ⟨i,rfl⟩
    have he := hu _ (fun _ h => hgen _ h) hf
    intro ω hω
    refine Submodule.span_le.mpr ?_ (hs ω hω)
    rintro _ ⟨q,hq,rfl⟩
    have hq' := he q hq
    rwa [Submodule.mem_comap,proj_log] at hq'

end Eliminate

variable {I M K : Type} [Field M] [Field K] [Algebra M K] [CharZero K]
  [Fintype I] [DecidableEq I] {x : I → K}

open Eliminate Marked
lemma Word.relative_ne (hx : IsTranscendenceBasis M x) {n : ℕ} {y : I → K}
    (h : Word M n x y) : relative hx y ≠ 0 := by
  have hy := h.basis hx
  rw [compose hx hy,relative_self hy]
  exact mul_ne_zero ((basis_iff hx).mp hy)
    (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hy.1.ne_zero i))

omit [DecidableEq I] in
private lemma horizontal [CharZero M] (hx : IsTranscendenceBasis M x) :
    dSpan ℚ (base M (Set.range x)) = ⊤ := by
  let L := dSpan ℚ (base M (Set.range x))
  let p := KaehlerDifferential.map ℚ M K K
  have h : LinearMap.ker p ≤ L := by
    rw [show LinearMap.ker p = _ from ker_relative K]
    exact dSpan_mono Set.subset_union_left
  apply top_unique
  intro ω _
  let c := (kaehlerBasis hx).repr (p ω)
  let z := ∑ i, c i • D ℚ K (x i)
  have hz : p z = p ω := by
    unfold z
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((kaehlerBasis hx).sum_repr (p ω))
    rw [map_smul,kaehlerBasis_apply]
    exact congrArg (fun a => c i • a) (map_D ℚ M K K (x i))
  have hl : z ∈ L := Submodule.sum_mem L fun i _ => L.smul_mem _
    (D_mem_dSpan (Or.inr (Set.mem_range_self _)))
  exact (L.sub_mem_iff_left hl).mp (h (LinearMap.mem_ker.mpr (by rw [map_sub,hz,sub_self])))

/-- All tuples from a fixed finite family are dominated by one word at
this valuation. M need not be contained in its valuation ring. -/
theorem word_at (hx : IsTranscendenceBasis M x) {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (hQ : ∀ q, w (algebraMap ℚ K q) ≤ 1) (S : Finset K) :
    ∃ (y : I → K) (n : ℕ), Word M n x y ∧
      ∀ f : I → K, (∀ i, f i ∈ S) → w (relative hx f) ≤ w (relative hx y) := by
  classical
  have : CharZero M := CharZero.of_module K
  let O := w.valuationSubring
  obtain ⟨y,n,hw,_,h⟩ := capture O hQ Finset.univ x hx (S.image (dlog ℚ))
    (by intro ω hω; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hω; exact dlog_mem ℚ O _)
    (by rw [Finset.coe_univ,Set.image_univ,horizontal hx]; exact fun _ _ => trivial)
  refine ⟨y,n,hw,fun f hf => ?_⟩
  let b := (kaehlerBasis hx).det
  let l : Ω[K⁄M] [⋀^I]→ₗ[O] K :=
    ⟨b.toMultilinearMap.restrictScalars O,b.map_eq_zero_of_eq'⟩
  have hy := hw.relative_ne hx
  have he : O.valuation (relative hx f) ≤ O.valuation (relative hx y) :=
    (volume O l (dlog M ∘ y) (dlog M ∘ f) hy (fun i => by
      have h₀ := h _ (Finset.mem_image_of_mem _ (hf i))
      rwa [proj_log] at h₀)).1
  have hv : relative hx f / relative hx y ∈ O := by
    rw [← O.valuation_le_one_iff,map_div₀,div_le_one₀ (O.valuation.pos_iff.mpr hy)]
    exact he
  change w (_ / _) ≤ 1 at hv
  rwa [map_div₀,div_le_one₀ (w.pos_iff.mpr hy)] at hv

end VojtaGVF.Bonus
