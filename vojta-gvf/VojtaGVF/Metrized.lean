module

public import VojtaGVF.ModelExtension
import OAI.NumberTheory.Vojta.Comparison.Variety
import OAI.NumberTheory.Vojta.Comparison.WeilHeight
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator

/-!
# 具体的な計量と高さによる (V)

定義体、モデル、計量、対数標準束の存在に関する OpenAI の比較定理を使う。
全ての補助データが実際に選べ、任意の非零ベクトルで高さを計算できることを確認する。
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta Comparison
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

namespace VojtaGVF.BoundaryModel

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ sp K} {L : X.Modules}

/-- The input to the local formula for a height. A choice of basis at
each stalk is used to write a nonzero vector as a scalar. -/
structure HeightData (π : X ⟶ sp K) (L : X.Modules) where
  m : Model π L
  b : StalkCoordinates L
  H : Hermitian π b

variable [IsIntegral X] [IsProper π]

theorem exists_data (π : X ⟶ sp K) [IsProper π] (hL : IsLine L) :
    ∃ g : HeightData π L, IsIntegral g.m.Y ∧ Flat g.m.base := by
  have h := (arithmetic π).weil L hL
  obtain ⟨m,hi,hf⟩ := h.model
  obtain ⟨b⟩ := (lineFacts X).coords L hL
  obtain ⟨H⟩ := h.hermitian b
  exact ⟨⟨m,b,H⟩,hi,hf⟩

/-- No enlargement of the prescribed set of primes is required.
The reduced closure is one possible boundary model. -/
theorem exists_counting (π : X ⟶ sp K) [IsProper π] (D : X.IdealSheafData)
    (S : Finset (Primes K)) :
    ∃ M : CountingModel π, M.S₀ = S ∧ IsIntegral M.Y ∧ Flat M.model ∧
      ∃ B : Set M.Y, IsClosed B ∧ M.j ⁻¹' B = D.support := by
  obtain ⟨M,he,hi,hf⟩ := (arithmetic π).model S
  have : IsPreimmersion M.j := (model M).preimmersion
  exact ⟨M,he,hi,hf,closure (M.j '' (D.support : Set X)),isClosed_closure,
    (M.j.isEmbedding.closure_eq_preimage_closure_image _).symm.trans D.support.isClosed.closure_eq⟩

/-- Exact evaluation is compatible with all choices of the minimal
field, larger evaluation field and nonzero vector. -/
theorem exact_formula (hL : IsLine L) (g : HeightData π L) :
    ∃ h : AlgPt π → ℝ, Weil L h ∧
      ∀ (x : AlgPt π) (P : FieldOfDefinition x) (F : Type) [Field F] [NumberField F]
        [Algebra K F] (i : P.F →ₐ[K] F) (a : F), a ≠ 0 →
        formula g.m g.b g.H (along i P.desc) a = h x := by
  obtain ⟨f,h⟩ := ((arithmetic π).weil L hL).exactHeight g.m g.b g.H
  refine ⟨fun x => f (supp x.val), ⟨g.m,g.b,g.H,0,?_⟩,?_⟩
  · intro x P
    simp only [h P.desc 1 one_ne_zero, (arithmetic π).supp_desc x P, sub_self, abs_zero, le_rfl]
  intro x P F _ _ _ i a ha
  rw [h _ _ ha,along_support,(arithmetic π).supp_desc x P]

variable [Smooth π] {D : X.IdealSheafData} {A : X.Modules}

theorem canonical (π : X ⟶ sp K) [IsProper π] [Smooth π] (hD : HasNormalCrossings D) :
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧
      IsLogCanonicalBundle π D (logCanonicalBundle π D) ∧ Nonempty (HeightData π (logCanonicalBundle π D)) := by
  have h := logFacts π
  obtain ⟨hr,hc,_⟩ := h.divisor _ hD
  obtain ⟨hl,hu⟩ := h.canonical _ hD
  obtain ⟨g,_⟩ := exists_data π hl
  exact ⟨hr,hc,(hu _).mpr ⟨Iso.refl _⟩,⟨g⟩⟩

/-- (V) evaluated by the local formulas, with no abstract height or
minimal-field parameter. Any realization of K_X + D can be used. -/
theorem metrized (hD : HasNormalCrossings D)
    (hL : IsLogCanonicalBundle π D L) (hA : IsLine A) (b : Big π A)
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (f : HeightData π L) (g : HeightData π A) (M : CountingModel π), ∃ C : ℝ,
      ∀ B : Set M.Y, IsClosed B → M.j ⁻¹' B = D.support →
      ∀ x : AlgPt π, supp x.val ∉ Z → Module.finrank K (field x).F ≤ r →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (i : (field x).F →ₐ[K] F),
      ∀ a t : F, a ≠ 0 → t ≠ 0 →
        let y := along i (field x).desc
        formula f.m f.b f.H y a ≤ normalizedLogDiscriminant F + count M B y +
          ε * formula g.m g.b g.H y t + C := by
  obtain ⟨Z,hZ,hne,hs,h⟩ := extended D hD hA b r hr he
  refine ⟨Z,hZ,hne,hs,fun f g M => ?_⟩
  obtain ⟨hl,hu⟩ := (logFacts π).canonical D hD
  obtain ⟨e⟩ := (hu _).mp hL
  have hL' := (lineFacts X).iso _ _ e hl
  obtain ⟨f',hf,ef⟩ := exact_formula hL' f
  obtain ⟨g',hg,eg⟩ := exact_formula hA g
  obtain ⟨C,hC⟩ := h f' g' (((arithmetic π).weil L hL').iso _ e.symm _ hf) hg M 0
  refine ⟨C,?_⟩
  intro B hB hBD x hx hd F _ _ _ i a t ha ht
  dsimp only
  rw [ef x (field x) F i a ha,eg x (field x) F i t ht]
  simpa only [sub_zero] using hC B hB hBD x (field x) hx hd F i

end VojtaGVF.BoundaryModel
