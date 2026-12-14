module

public import VojtaGVF.Consequences
public import OAI.NumberTheory.Vojta.Comparison.Counting
import OAI.NumberTheory.Vojta.Geometry.Height.Center
import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated
import all OAI.NumberTheory.Vojta.Geometry.Counting.Truncation
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
import Mathlib.Tactic.Linarith

/-!
§9. A boundary with extra vertical components. Only its support
and pullback to the generic fibre enter. The constants here are uniform
even as the field of definition varies through all finite extensions.
-/

@[expose] public section
noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry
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

/-- The same normalization as OAI's `count`, for a specified closed support
on the proper model, including any vertical components. -/
def hit [Algebra K F] (x : Pt π F) (w : Primes F) : Prop :=
  Good M w ∧ ∃ y : sp (dvr w) ⟶ M.Y,
    spMap (dvr w).subtype ≫ y = x.val ≫ M.j ∧ supp y ∈ B

def count [Algebra K F] (x : Pt π F) : ℝ :=
  (∑ᶠ w, if hit M B x w then logAbsoluteNorm w else 0) / Module.finrank ℚ F

def extra : Set (Option Nat.Primes) :=
  {b | ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x : X.pt F)
      (v : Place F) (y : M.Y),
    v.base = b ∧ (∃ w, v = .fin w ∧ ∃ z : M.Y.pt (finRing w),
      z.map (finRing w).subtype = M.j.pt x ∧ z.support = y) ∧
    y ∈ B ∧ y ∉ closure (M.j '' (M.j ⁻¹' B))}

/-- Uniform in all residue degrees, all points, and all extensions. -/
theorem finite_extra (hB : IsClosed B) : (extra M B).Finite := by
  let s := extra M B
  by_contra hi
  have : Infinite s := Set.infinite_coe_iff.mpr hi
  choose E ff nf x v y hv hy hb he using (fun b : s => b.property)
  let u := Ultrafilter.of (cofinite (α := s))
  have mv : Tendsto (fun b => (v b).base) u cofinite := by
    simp_rw [hv]
    exact Subtype.val_injective.tendsto_cofinite.mono_left (Ultrafilter.of_le _)
  have : IsProper π := MorphismProperty.of_isPullback (P := @IsProper) M.genericFibre M.proper
  obtain ⟨c,hc⟩ := centerSpec.exists_center π u x v
  have : AlgebraicGeometry.IsNoetherian M.Y := (model M).noetherian
  have : IsSeparated M.model := M.proper.toIsSeparated
  have : M.Y.IsSeparated := Geometry.sep_of_sep M.model
  have : SpectralSpace M.Y := ⟨⟩
  have lim := Spectral.isLimit_lim (u.map y)
  rw [centerSpec.unique (Geometry.ReductionModel.center_limit (x := fun b => M.j.pt (x b)) mv (.of_forall hy) lim)
    (hc.map M.j)] at lim
  have hc' : M.j c ∈ B := by
    obtain ⟨b,t⟩ := (Geometry.ReductionModel.patch lim hB.isOpen_compl).exists
    exact of_not_not fun h => t.mp h (hb b)
  have hc'' : M.j c ∈ closure (M.j '' (M.j ⁻¹' B)) :=
    subset_closure ⟨c,hc',rfl⟩
  obtain ⟨b,t⟩ := (Geometry.ReductionModel.patch lim
    (s := (closure (M.j '' (M.j ⁻¹' B)))ᶜ) isClosed_closure.isOpen_compl).exists
  exact t.mpr (he b) hc''

variable [Algebra K F]

theorem hit_of_closure (hB : IsClosed B) (e : M.j ⁻¹' B = D)
    (x : Pt π F) (w : Primes F) (h : Hit M D x w) : hit M B x w := by
  subst D
  rcases h with ⟨hg,y,hy,hd⟩
  exact ⟨hg,y,hy,closure_minimal (Set.image_preimage_subset M.j B) hB hd⟩

theorem hit_iff (hB : IsClosed B) (e : M.j ⁻¹' B = D)
    (x : Pt π F) {w : FinPlace F} (hw : w.place.base ∉ extra M B) :
    hit M B x w ↔ Hit M D x w := by
  refine ⟨?_,hit_of_closure M B hB e x w⟩
  subst D
  rintro ⟨hg,y,hy,hd⟩
  refine ⟨hg,y,hy,of_not_not fun hn => hw ?_⟩
  exact ⟨F,inferInstance,inferInstance,schemePoint x,w.place,supp y,rfl,
    ⟨w,rfl,⟨y⟩,Scheme.pt.ext hy,rfl⟩,hd,hn⟩

def value (x : Pt π F) : Place F → ℝ
  | .inf _ => 0
  | .fin w => if hit M B x w then Real.log w.step else 0

lemma count_eq_mean (x : Pt π F) :
    count M B x = ∑ᶠ v, v.weight * value M B x v := by
  let f (v : Place F) := v.weight * value M B x v
  have : count M B x = ∑ᶠ w, f (.fin w) := by
    rw [count,div_eq_mul_inv,finsum_mul]
    refine finsum_congr fun w => ?_
    by_cases h : hit M B x w
    · simp only [h,ite_true,f,value,logAbsoluteNorm,← FinPlace.step_pow_deg w,Real.log_pow,
        Place.weight,Place.deg_fin]
      ring
    · simp [h,f,value]
  rw [this,← finsum_mem_range (g := Place.fin) (f := f) (fun _ _ => Place.fin.inj)]
  refine finsum_congr fun v => ?_
  cases v <;> simp [f,value]

lemma value_eq (hB : IsClosed B) (e : M.j ⁻¹' B = D)
    (x : Pt π F) (v : Place F) (hv : v.base ∉ extra M B) :
    value M B x v = (model M).localCount D (schemePoint x) v := by
  cases v with
  | inf _ => rfl
  | fin w =>
    exact if_congr ((hit_iff M B hB e x hv).trans (Comparison.hit_iff M D x w)) rfl rfl

theorem finite_value (hB : IsClosed B) (e : M.j ⁻¹' B = D)
    (x : Pt π F) (hx : supp x.val ∉ D) : Function.HasFiniteSupport (value M B x) := by
  have hD : IsClosed D := e ▸ hB.preimage M.j.continuous
  have h := countSpec.finite_local (model M) hD (schemePoint x) hx
  have hc := (Geometry.ReductionModel.tendsto_base (F := F)).eventually
    (finite_extra M B hB).eventually_cofinite_notMem
  exact (h.union (mem_cofinite.mp hc)).subset fun v hv => by
    by_cases he : v.base ∉ extra M B
    · exact Or.inl fun hz => hv ((value_eq M B hB e x v he).trans hz)
    · exact Or.inr he

/-- Extra components only increase the count, by a bounded amount. -/
theorem compare (hB : IsClosed B) (e : M.j ⁻¹' B = D) :
    ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] [Algebra K E] (x : Pt π E),
      supp x.val ∉ D → 0 ≤ count M B x - OAI.NumberTheory.Vojta.count M D x ∧
        count M B x - OAI.NumberTheory.Vojta.count M D x ≤ C := by
  let cap := Geometry.ReductionModel.cap
  let s := extra M B
  have hs : (Function.support (s.indicator cap)).Finite :=
    (finite_extra M B hB).subset fun _ hb => of_not_not fun h =>
      hb (Set.indicator_of_notMem h _)
  refine ⟨∑ᶠ b, s.indicator cap b, ?_⟩
  intro E _ _ _ x hx
  have hD : IsClosed D := e ▸ hB.preimage M.j.continuous
  have ho := countSpec.finite_local (model M) hD (schemePoint x) hx
  have hp := finite_value M B hB e x hx
  rw [count_eq_mean,count_eq,Geometry.ReductionModel.count_eq_mean]
  constructor
  · apply sub_nonneg.mpr
    have hm := Geometry.PlaceBound.weighted_sub_le 0 ho hp (fun v => by
      rw [Finsupp.coe_zero,Pi.zero_apply,sub_nonpos]
      cases v with
      | inf _ => exact le_rfl
      | fin w =>
        simp only [Geometry.ReductionModel.localCount,value]
        have h := (Comparison.hit_iff M D x w).mpr
        split
        · exact le_of_eq (ite_eq_left (hit_of_closure M B hB e x w (h ‹_›))).symm
        · exact ite_nonneg (Real.log_nonneg w.one_lt_step.le) le_rfl)
    simpa only [Finsupp.coe_zero,Pi.zero_apply,finsum_zero,sub_nonpos] using hm
  refine Geometry.PlaceBound.weighted_sub_le (Finsupp.ofSupportFinite _ hs) hp ho fun v => ?_
  rw [Finsupp.ofSupportFinite_coe]
  by_cases hv : v.base ∈ s
  · rw [Set.indicator_of_mem hv]
    apply (sub_le_self _ ((model M).localCount_nonneg D (schemePoint x) v)).trans
    cases v with
    | inf _ => exact le_rfl
    | fin w =>
      have he := le_self_pow₀ w.one_lt_step.le w.e_pos.ne'
      rw [w.step_pow_e] at he
      simp only [value,Place.base_fin,cap,Geometry.ReductionModel.cap]
      split
      · exact Real.log_le_log w.step_pos he
      · exact Real.log_nonneg (w.one_lt_step.le.trans he)
  · rw [Set.indicator_of_notMem hv,value_eq M B hB e x v hv,sub_self]

/-- Both the set of excluded places and the proper model may change.
There is no degree restriction in this comparison. -/
theorem change (hB : IsClosed B) (e : M.j ⁻¹' B = D)
    (N : CountingModel π) (T : Set N.Y) (hT : IsClosed T) (a : N.j ⁻¹' T = D) :
    ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] [Algebra K E] (x : Pt π E),
      supp x.val ∉ D → |count M B x - count N T x| ≤ C := by
  have hD : IsClosed D := e ▸ hB.preimage M.j.continuous
  obtain ⟨m,hm⟩ := compare M B hB e
  obtain ⟨n,hn⟩ := compare N T hT a
  obtain ⟨d,hd⟩ := Geometry.heightCertificate.change_count (model M) (model N) hD
  refine ⟨m+d+n,?_⟩
  intro E _ _ _ x hx
  have h₁ := hm x hx
  have h₂ := hn x hx
  rw [count_eq] at h₁ h₂
  have h₃ := abs_le.mp (hd (schemePoint x) hx)
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃],by linarith only [h₁,h₂,h₃]⟩

variable [IsProper π]

lemma support_desc (x : AlgPt π) (P : FieldOfDefinition x) :
    supp P.desc.val = supp x.val := by
  rw [(fieldOfDefinition_subsingleton x).elim P (field x)]
  exact (points x).support_desc

lemma count_le (hB : IsClosed B) (e : M.j ⁻¹' B = D)
    (x : AlgPt π) (P : FieldOfDefinition x) (hx : supp x.val ∉ D) :
    OAI.NumberTheory.Vojta.count M D P.desc ≤ count M B P.desc := by
  obtain ⟨_,h⟩ := compare M B hB e
  exact sub_nonneg.mp (h P.desc (by rwa [support_desc])).1

section Main
variable [IsIntegral X] [Smooth π] (D : X.IdealSheafData) (hD : HasNormalCrossings D)
  {A : X.Modules} (hA : IsLine A) (b : Big π A) (r : ℕ) (hr : 1 ≤ r)
  {ε : ℝ} (hε : 0 < ε)

include hD hA b hr hε in
/-- (V). The exceptional set works for every proper model and every
choice of heights. For fixed heights and model even the constant is
uniform in the closed support above D. Use δ = 0 for absolute and
δ = d(K) for relative discriminant. -/
theorem main :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (f g : AlgPt π → ℝ), Weil (logCanonicalBundle π D) f → Weil A g →
      ∀ (M : CountingModel π) (δ : ℝ), ∃ C : ℝ,
        ∀ (B : Set M.Y), IsClosed B → M.j ⁻¹' B = D.support →
        ∀ (x : AlgPt π) (P : FieldOfDefinition x),
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          f x ≤ normalizedLogDiscriminant P.F - δ + count M B P.desc + ε * g x + C := by
  obtain ⟨R⟩ := countSpec.exists_model π
  let N : CountingModel π := ⟨R.S,R.Y,R.model,R.proper,R.j,R.pb⟩
  obtain ⟨Z,hZ,nZ,dZ,h⟩ := truncated_height_inequality X π D hD A hA b N r hr ε hε
  refine ⟨Z,hZ,nZ,dZ,fun f g hf hg M δ => ?_⟩
  obtain ⟨C,hC⟩ := h f g hf hg
  obtain ⟨c,hc⟩ := Geometry.heightCertificate.change_count (model N) (model M) D.support.isClosed
  refine ⟨C+c+δ,fun B hB e x P hx hn => ?_⟩
  have hx' : supp x.val ∉ D.support := fun h => hx (dZ h)
  have h₀ := hC x P hx hn
  have h₁ := count_le M B hB e x P hx'
  rw [count_eq] at h₀ h₁
  have h₂ := (abs_le.mp (hc (schemePoint P.desc)
    (show supp P.desc.val ∉ D.support by rwa [support_desc]))).2
  linarith only [h₀,h₁,h₂]

include hD hA b hr hε in
/-- In positive dimension the additive constant may be prescribed. -/
theorem prescribed (hd : 0 < topologicalKrullDim X)
    {f g : AlgPt π → ℝ} (hf : Weil (logCanonicalBundle π D) f) (hg : Weil A g)
    (δ C : ℝ) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (B : Set M.Y), IsClosed B → M.j ⁻¹' B = D.support →
      ∀ (x : AlgPt π) (P : FieldOfDefinition x), supp x.val ∉ Z → Module.finrank K P.F ≤ r →
        f x ≤ normalizedLogDiscriminant P.F - δ + count M B P.desc + ε * g x + C := by
  obtain ⟨Z,hZ,nZ,dZ,h⟩ :=
    prescribed_constant π hA b hg D hD M r hr hf hd hε (C-δ)
  refine ⟨Z,hZ,nZ,dZ,fun B hB e x P hx hn => ?_⟩
  have hx' : supp x.val ∉ D.support := fun h => hx (dZ h)
  linarith only [h x P hx hn,count_le M B hB e x P hx']

end Main

end VojtaGVF.BoundaryModel
