module

public import VojtaGVF.Projection
public import VojtaGVF.BoundaryModel
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
import Mathlib.Tactic.Linarith

/-!
評価体を拡大したときのモデル上の接触。局所環に沿って持ち上げられた中心を比較してから、
切断計数と判別式の単調性を適用する。拡大先を最小定義体と取り違えない。
-/

@[expose] public section
noncomputable section
open Filter Topology Module CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Vojta Comparison
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

namespace VojtaGVF.BoundaryModel
open OAI.NumberTheory.Vojta.Geometry (ReductionModel centerSpec countSpec finRing)
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {X : Scheme.{0}} {π : X ⟶ sp K} (M : CountingModel π) (B : Set M.Y)
  {D : Set X}


variable {L : Type} [Field L] [NumberField L] [Algebra K F] [Algebra K L] (i : F →ₐ[K] L)

open Geometry

def along (x : Pt π F) : Pt π L :=
  ⟨((schemePoint x).map i.toRingHom).hom, by
    have h : π.pt ((schemePoint x).map i.toRingHom) = Sp.pt (algebraMap K L) := by
      rw [Scheme.pt.pt_map, (points x).liesOver, Sp.pt_map]
      exact congrArg _ (RingHom.ext fun a => i.commutes a)
    exact congrArg Scheme.pt.hom h⟩

omit [NumberField K] [NumberField F] [NumberField L] in
lemma along_support (x : Pt π F) : supp (along i x).val = supp x.val :=
  (schemePoint x).support_map i.toRingHom

lemma good_along (x : Pt π F) (w : FinPlace L) :
    Good M w ↔ Good M (w.comap i.toRingHom) := by
  rw [good_iff M (along i x), good_iff M x, (points _).liesOver, (points _).liesOver,
    Sp.toRingHom_pt, Sp.toRingHom_pt, ← FinPlace.comap_comp]
  rw [show i.toRingHom.comp (algebraMap K F) = algebraMap K L from RingHom.ext fun a => i.commutes a]

def restrict (w : FinPlace L) : finRing (w.comap i.toRingHom) →+* finRing w :=
  (i.toRingHom.comp (finRing (w.comap i.toRingHom)).subtype).codRestrict _
    (fun a => (mem_finRing w _).mpr ((w.abv_comap i.toRingHom _).symm.trans_le
      ((mem_finRing _ _).mp a.property)))

instance restrict_local (w : FinPlace L) : IsLocalHom (restrict i w) where
  map_nonunit a h := by
    rw [val_unit, FinPlace.abv_comap]
    exact (val_unit w (restrict i w a)).mp h

lemma criterion (x : Pt π F) {w : FinPlace F} (hw : Good M w)
    (z : M.Y.pt (finRing w)) (hz : z.map (finRing w).subtype = M.j.pt (schemePoint x)) :
    hit M B x w ↔ z.support ∈ B := by
  refine ⟨?_, fun h => ⟨hw,z.hom,congrArg Scheme.pt.hom hz,h⟩⟩
  rintro ⟨-,y,hy,h⟩
  rw [((model M).extension (schemePoint x) ((good_iff M x w).mp hw)).unique hz
    (show (⟨y⟩ : M.Y.pt (finRing w)).map (finRing w).subtype = _ from Scheme.pt.ext hy)]
  exact h

/-- 同じモデルと閉集合を用いる。整数環の間の局所準同型で中心は変わらない。 -/
theorem hit_along (x : Pt π F) (w : FinPlace L) :
    hit M B (along i x) w ↔ hit M B x (w.comap i.toRingHom) := by
  by_cases hg : Good M w
  · have hv := (good_along M i x w).mp hg
    obtain ⟨z,hz,-⟩ := (model M).extension (schemePoint x) ((good_iff M x _).mp hv)
    have ht : (z.map (restrict i w)).map (finRing w).subtype =
        M.j.pt (schemePoint (along i x)) := by
      change _ = M.j.pt ((schemePoint x).map i.toRingHom)
      rw [Scheme.pt.pt_map]
      change _ = ((model M).j.pt (schemePoint x)).map i.toRingHom
      rw [← hz, Scheme.pt.map_map, Scheme.pt.map_map]
      rfl
    rw [criterion M B _ hg _ ht, criterion M B _ hv _ hz]
    exact iff_of_eq (congrArg (· ∈ B) (z.support_map (restrict i w)))
  · have hv := (good_along M i x w).not.mp hg
    exact ⟨fun h => (hg h.1).elim, fun h => (hv h.1).elim⟩

def indicator (x : Pt π F) : Place F → ℝ
  | .inf _ => 0
  | .fin w => if hit M B x w then 1 else 0

lemma indicator_eq (x : Pt π F) (v : Place F) :
    Joint.once v (indicator M B x v) = value M B x v := by
  cases v with
  | inf _ => simp [Joint.once, indicator, value]
  | fin w =>
    change Joint.once w.place _ = _
    by_cases h : hit M B x w <;> simp [Joint.once, FinPlace.place, indicator, value, h,
      Geometry.ArithmeticJacobian.step_eq_log]

lemma indicator_map (x : Pt π F) : indicator M B (along i x) =
    indicator M B x ∘ Place.comap i.toRingHom := by
  funext v
  cases v with
  | inf _ => rfl
  | fin w => simp only [indicator, Function.comp_apply, Place.comap_fin, hit_along]

lemma count_as_tower (x : Pt π F) :
    count M B x = Tower.count (indicator M B x) := by
  rw [Tower.count, count_eq_mean]
  simp_rw [indicator_eq]

lemma indicator_finite (hB : IsClosed B) (x : Pt π F) (hx : supp x.val ∉ M.j ⁻¹' B) :
    Function.HasFiniteSupport (indicator M B x) := by
  refine (finite_value M B hB rfl x hx).subset ?_
  rintro (v|v) hv
  · exact (hv rfl).elim
  · change indicator M B x (.fin v) ≠ 0 at hv
    have h : hit M B x v := of_not_not fun hn => hv (ite_eq_right hn)
    change value M B x (.fin v) ≠ 0
    rw [value, ite_eq_left h]
    exact (Real.log_pos v.one_lt_step).ne'

/-- 任意のモデルの台で、元の点を拡大先でも評価する。
`B` に垂直成分があっても余分な定数は不要。 -/
theorem extension (hB : IsClosed B) (x : Pt π F) (hx : supp x.val ∉ M.j ⁻¹' B) :
    count M B (along i x) ≤ count M B x ∧
      count M B x + normalizedLogDiscriminant F ≤
        count M B (along i x) + normalizedLogDiscriminant L := by
  have h := Tower.relative_bounds i.toRingHom (indicator_finite M B hB x hx)
  rw [← indicator_map, ← count_as_tower, ← count_as_tower] at h
  refine ⟨sub_nonneg.mp h.1, ?_⟩
  change count M B x + Different.disc F ≤ _ + Different.disc L
  linarith only [h.2]

theorem unchanged (hB : IsClosed B) (x : Pt π F) (hx : supp x.val ∉ M.j ⁻¹' B) :
    count M B x = count M B (along i x) ↔
      ∀ w : FinPlace L, hit M B (along i x) w → w.relE i.toRingHom = 1 := by
  rw [count_as_tower, count_as_tower, indicator_map,
    Tower.count_eq_iff _ (indicator_finite M B hB x hx)]
  refine forall_congr' fun w => ?_
  rw [hit_along]
  change (0 < indicator M B x (.fin _) → _) ↔ _
  by_cases h : hit M B x (w.comap i.toRingHom)
  · rw [indicator, ite_eq_left h]
    exact ⟨fun e _ => e zero_lt_one, fun e _ => e h⟩
  · rw [indicator, ite_eq_right h]
    exact ⟨fun _ hh => (h hh).elim, fun _ hh => (lt_irrefl _ hh).elim⟩

variable [IsProper π] [IsIntegral X] [Smooth π] (D : X.IdealSheafData)
  (hD : HasNormalCrossings D) {A : X.Modules} (hA : IsLine A) (b : Big π A)
  (r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)

include hD hA b hr hε in
/-- (V) は点の最小定義体の次数だけを制限して、任意の拡大先で評価できる。
評価体の選択は定数 `C` を決めた後でよい。 -/
theorem extended :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (f g : AlgPt π → ℝ), Weil (logCanonicalBundle π D) f → Weil A g →
      ∀ (M : CountingModel π) (δ : ℝ), ∃ C : ℝ,
        ∀ (B : Set M.Y), IsClosed B → M.j ⁻¹' B = D.support →
        ∀ (x : AlgPt π) (P : FieldOfDefinition x),
          supp x.val ∉ Z → finrank K P.F ≤ r →
          ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (i : P.F →ₐ[K] L),
            f x ≤ normalizedLogDiscriminant L - δ + count M B (along i P.desc) + ε * g x + C := by
  obtain ⟨Z,hZ,nZ,dZ,h⟩ := main D hD hA b r hr hε
  refine ⟨Z,hZ,nZ,dZ,fun f g hf hg M δ => ?_⟩
  obtain ⟨C,hC⟩ := h f g hf hg M δ
  refine ⟨C,?_⟩
  intro B hB e x P hx hr L _ _ _ i
  have hp : supp P.desc.val ∉ M.j ⁻¹' B := by
    rw [support_desc, e]
    exact fun h => hx (dZ h)
  linarith only [hC B hB e x P hx hr, (extension M B i hB P.desc hp).2]

end VojtaGVF.BoundaryModel
