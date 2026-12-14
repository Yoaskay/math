module

public import VojtaGVF.Valuations
public import VojtaGVF.LinearSystem
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Chart
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula

@[expose] public section
noncomputable section

namespace VojtaGVF.SmallField

section FiniteModel
open Filter Topology IntermediateField
open scoped Classical
open OAI.NumberTheory.Transcendence
open Charts Marked

variable {M E I R T U W : Type} [Field M] [Field E] [Algebra M E] [CharZero M] [CharZero E]
  [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)

omit [CharZero E] [Fintype I] [DecidableEq I] in
private theorem restricted_basis {N : Type} [Field N] [Algebra N E]
    {F : IntermediateField N E} {y : I → F}
    (hy : IsTranscendenceBasis N y) (J : IntermediateField F E)
    [Algebra.IsAlgebraic F J] :
    IsTranscendenceBasis N (fun i =>
      (⟨algebraMap F J (y i), (algebraMap F J (y i)).property⟩ : J.restrictScalars N)) := by
  exact hy.algebraMap_comp (A := J)

omit [DecidableEq I] [Fintype I] in
private theorem restrict_finite {N : Type} [Field N] [Algebra N E] {F : IntermediateField N E}
    (J : IntermediateField F E) (h : Algebra.EssFiniteType ℚ J) :
    Algebra.EssFiniteType ℚ (J.restrictScalars N) := h

omit [DecidableEq I] in
private theorem part {N : Type} [Field N] [CharZero N] [Algebra N E]
    [Algebra.EssFiniteType ℚ N] (h₀ : AlgebraicIndependent N x) (data : Finset E)
    (h : ∀ a : data, IsAlgebraic (adjoin N (Set.range x)) a.val) :
    ∃ L : IntermediateField N E, Algebra.EssFiniteType ℚ L ∧
      (∀ e ∈ data, e ∈ L) ∧
      ∃ y : I → L, IsTranscendenceBasis N y ∧ L.val ∘ y = x := by
  let F := adjoin N (Set.range x)
  let J := adjoin F (data : Set E)
  have : Algebra.EssFiniteType N F :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range _))
  have := Algebra.EssFiniteType.comp ℚ N F
  have : Algebra.EssFiniteType F J := essFiniteType_iff.mpr (fg_adjoin_of_finite data.finite_toSet)
  have hj := Algebra.EssFiniteType.comp ℚ F J
  have : Algebra.IsAlgebraic F J :=
    isAlgebraic_adjoin fun a ha => (h ⟨a, ha⟩).isIntegral
  let y (i : I) : F := ⟨x i,subset_adjoin _ _ (Set.mem_range_self _)⟩
  have hy : IsTranscendenceBasis N y := basis_of_adjoin h₀
  refine ⟨J.restrictScalars N,restrict_finite J hj,?_,_,restricted_basis hy J,?_⟩
  · intro e he
    rw [mem_restrictScalars]
    exact subset_adjoin F (data : Set E) he
  · ext i
    rfl

include hx in
omit [DecidableEq I] in
theorem finite_model (keep : Finset M) (data : Finset E) :
    ∃ N : IntermediateField ℚ M, ∃ L : IntermediateField N E,
      Algebra.EssFiniteType ℚ N ∧ Algebra.EssFiniteType ℚ L ∧
      (∀ r ∈ keep, r ∈ N) ∧ (∀ e ∈ data, e ∈ L) ∧
      ∃ y : I → L, IsTranscendenceBasis N y ∧ L.val ∘ y = x := by
  obtain ⟨N,hN,hk,h⟩ := finite_coefficients hx keep (fun a : data => a.val)
  obtain ⟨L,hL,hd,hy⟩ := part (hx.1.restrictScalars (algebraMap N M).injective) data h
  exact ⟨N,L,hN,hL,hk,hd,hy⟩

variable [Fintype T] [Fintype W] (a : R → E) (b : T → E) (c : U → E) (d : W → E)

omit [CharZero M] in
lemma tests_iff (s : E) (q : Witness hx a c) (O : ValuationSubring E) :
    (∀ y ∈ tests hx a b c d s q, y ∈ O) ↔
      (∀ i, q.y.val i ∈ O) ∧
      (∀ j, b j / (a q.i * (s * relative hx q.y.val)) ∈ O) ∧
      (∀ i j, d j / (c q.j * q.y.val i) ∈ O) := by
  simp only [tests,Finset.forall_mem_union,Finset.forall_mem_image,Finset.mem_univ,
    forall_const,Prod.forall,and_assoc]

variable {s : E} {N : IntermediateField ℚ M} {L : IntermediateField N E}
  {x' : I → L} {a' : R → L} {b' : T → L} {c' : U → L} {d' : W → L} {s' : L}

/-- Restrict a witness and its tests to a smaller field. -/
lemma descend_test (hx' : IsTranscendenceBasis N x')
    (ex : L.val ∘ x' = x) (ea : ∀ i, L.val (a' i) = a i) (eb : ∀ i, L.val (b' i) = b i)
    (ec : ∀ i, L.val (c' i) = c i) (ed : ∀ i, L.val (d' i) = d i) (es : L.val s' = s)
    (q : Witness hx a c) (hq : ∀ i, q.y.val i ∈ L) (O : ValuationSubring E)
    (h : ∀ e ∈ tests hx a b c d s q, e ∈ O) :
    ∃ q' : Witness hx' a' c', ∀ e ∈ tests hx' a' b' c' d' s' q', e ∈ O.comap L.val.toRingHom := by
  let z (i : I) : L := ⟨q.y.val i,hq i⟩
  have hz : L.val (relative hx' z) = relative hx q.y.val := by
    subst x
    exact (relative_square hx' hx z).symm
  have hn : relative hx' z ≠ 0 := (map_ne_zero L.val).mp (hz.trans_ne q.y.property)
  let q' : Witness hx' a' c' :=
    ⟨⟨z,hn⟩,q.i,q.j,(map_ne_zero L.val).mp ((ea _).trans_ne q.ha),
      (map_ne_zero L.val).mp ((ec _).trans_ne q.hc)⟩
  obtain ⟨hy,hu,ht⟩ := (tests_iff hx a b c d s q O).mp h
  refine ⟨q',(tests_iff ..).mpr ⟨fun i => hy i,fun i => ?_,fun i j => ?_⟩⟩
  · change L.val (b' i / (a' q.i * (s' * relative hx' z))) ∈ O
    rw [map_div₀,map_mul,map_mul,ea,eb,es,hz]
    exact hu _
  · change L.val (d' j / (c' q.j * z i)) ∈ O
    rw [map_div₀,map_mul,ed,ec]
    exact ht _ _

variable [Fintype R] [Fintype U]

/-- Descent preserves the valuation cover itself, not only the nonvanishing
of the Jacobians. The finite sets of base constants and of witnesses are
chosen before the field of definition. -/
theorem descend_cover (h : Covers hx a b c d s) :
    ∃ N : IntermediateField ℚ M, ∃ L : IntermediateField N E,
      Algebra.EssFiniteType ℚ N ∧ Algebra.EssFiniteType ℚ L ∧
      ∃ x' : I → L, ∃ hx' : IsTranscendenceBasis N x',
      ∃ (a' : R → L) (b' : T → L) (c' : U → L) (d' : W → L) (s' : L),
        (∀ i, L.val (a' i) = a i) ∧ (∀ i, L.val (b' i) = b i) ∧
        (∀ i, L.val (c' i) = c i) ∧ (∀ i, L.val (d' i) = d i) ∧
        L.val s' = s ∧ Covers hx' a' b' c' d' s' := by
  obtain ⟨keep,t,ht⟩ := finite_tests (algebraMap M E) (tests hx a b c d s) h
  let data := insert s (Finset.univ.image a ∪ Finset.univ.image b ∪
    Finset.univ.image c ∪ Finset.univ.image d ∪ t.biUnion fun q => Finset.univ.image q.y.val)
  obtain ⟨N,L,hN,hL,hk,hl,x',hx',ex⟩ := finite_model hx keep data
  have ha (i) : a i ∈ L := hl _ (by simp [data])
  have hb (i) : b i ∈ L := hl _ (by simp [data])
  have hc (i) : c i ∈ L := hl _ (by simp [data])
  have hd (i) : d i ∈ L := hl _ (by simp [data])
  have hs : s ∈ L := hl _ (Finset.mem_insert_self ..)
  refine ⟨N,L,hN,hL,x',hx',fun i => ⟨_,ha i⟩,fun i => ⟨_,hb i⟩,fun i => ⟨_,hc i⟩,
    fun i => ⟨_,hd i⟩,⟨_,hs⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl,?_⟩
  intro O ho
  obtain ⟨V,hV⟩ := RZ.exists_extension L.val.toRingHom O
  subst O
  obtain ⟨q,hq,he⟩ := ht V fun r hr => ho ⟨r,hk r hr⟩
  refine descend_test hx a b c d hx' ex (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) rfl q (fun i => hl _ ?_) V he
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨q,hq,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))

end FiniteModel

section LocalFrame
open Filter Topology MeasureTheory
open scoped ENNReal Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Marked Charts Joint Adelic Projective LinearSystem

variable {M E I R T U W : Type} [Field M] [Field E] [Algebra M E]
  [CharZero E] [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)
  [Fintype R] [Fintype T] [Fintype U] [Fintype W]
  {a : R → E} {b : T → E} {c : U → E} {d : W → E} {s : E}

omit [CharZero E] in
lemma ratio_le (v : AbsoluteValue E ℝ) {i : R} (ha : a i ≠ 0)
    (hb : b ≠ 0) {z : E} (hz : z ≠ 0) (h : ∀ j, v (b j / (a i * z)) ≤ 1) :
    logMax v b - logMax v a ≤ Real.log (v z) := by
  have ha' : a ≠ 0 := fun he => ha (congrFun he i)
  have h₁ := v.pos ha
  have h₂ := v.pos hz
  have hm : v (a i) ≤ normMax v a :=
    le_ciSup (Set.finite_range (fun k => v (a k))).bddAbove i
  have : Nonempty T := (Function.ne_iff.mp hb).nonempty
  rw [sub_le_iff_le_add,add_comm]
  change Real.log (normMax v b) ≤ Real.log (normMax v a) + _
  rw [← Real.log_mul (pos v ha').ne' h₂.ne']
  apply Real.log_le_log (pos v hb)
  refine ciSup_le fun j => ?_
  have hh := h j
  rw [map_div₀,map_mul,div_le_one (mul_pos h₁ h₂)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hm h₂.le)

variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Ultrafield u (Adelic.Rational ι)} (A : System u H φ) [Countable E]
local notation "V" => Fibre u (Adelic.Rational ι)

def valRing (v : V) := (OAI.NumberTheory.Transcendence.Gauss.toValuation
  (A.abs v) (A.nonarch v)).valuationSubring

/-- A generator of K+D and the equation of D are compared at the same
place. A single truncated contact pays for *all* nonunit coordinates. -/
theorem frame_le {v : V} (q : Witness hx a c) (hs : s ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : ∀ y ∈ tests hx a b c d s q, y ∈ valRing A v) :
    logMax (A.abs v) b - logMax (A.abs v) a - A.log s v -
      cutoff (logMax (A.abs v) c - logMax (A.abs v) d) (gap A.asLimit v) ≤ score hx A v q.y := by
  obtain ⟨hy,hb',hd'⟩ := (tests_iff ..).mp h
  refine sub_le_sub ?_ ?_
  · have h₁ := ratio_le (A.abs v) q.ha hb (mul_ne_zero hs q.y.property) hb'
    rw [map_mul,Real.log_mul ((A.abs v).pos hs).ne' ((A.abs v).pos q.y.property).ne',
      A.log_abs,A.log_abs] at h₁
    linarith only [h₁]
  · apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left ..))
    refine min_le_min ?_ le_rfl
    have h₀ (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
      rcases le_total r 0 with hr|hr
      · rw [max_eq_right hr, ENNReal.ofReal_of_nonpos hr,ENNReal.ofReal_zero]
      · rw [max_eq_left hr]
    conv_rhs => rw [← h₀]
    apply ENNReal.ofReal_le_ofReal
    refine Finset.sup'_le _ _ ?_
    rintro (_|i) _
    · exact le_max_right ..
    · change |A.log (q.y.val i) v| ≤ _
      have h₁ := ratio_le (A.abs v) q.hc hd (BaseChart.nonzero hx q.y i) (hd' i)
      rw [← A.log_abs,abs_of_nonpos (Real.log_nonpos ((A.abs v).nonneg _) (hy i))]
      exact le_max_of_le_left (by linarith only [h₁])

variable [CharZero M] [Algebra.EssFiniteType ℚ M] [Algebra.EssFiniteType ℚ E]

/-- The estimate for a finite system over a finitely generated base. -/
theorem bound (h0 : ∀ e, ∃ C, ∀ᶠ i in u, height ((φ e).rep i) ≤ C * H i)
    (hM : SmallBase M A) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0)
    (h : Covers hx a b c d s) : ht A b - ht A a ≤ count A c d := by
  obtain ⟨k,t,ht'⟩ := finite_tests (algebraMap M E) (tests hx a b c d s) h
  let g (v : V) := logMax (A.abs v) b - logMax (A.abs v) a
  let l (v : V) := cutoff (logMax (A.abs v) c - logMax (A.abs v) d) (gap A.asLimit v)
  have hg : Integrable g A.D.μ :=
    (LinearSystem.integrable A hb).sub (LinearSystem.integrable A ha)
  have test {D : Type} [Fintype D] {y : D → E} (hy : y ≠ 0) :=
    logMaxTest A.asLimit hy (X := fun j => (φ (y j)).rep) (fun j => Ultrafield.mk_rep _)
  have hl : Integrable l A.D.μ := (countIntegral ((test hc).sub (test hd))).1
  have he : (∫ v, g v - A.log s v - l v ∂A.D.μ) ≤ 0 := by
    refine relative_bound hx A h0 hM ((hg.sub (A.log_integrable _)).sub hl) fun δ hδ => ?_
    refine ⟨insert (anchor hx) (t.image Witness.y),Finset.mem_insert_self ..,fun v hv => ?_⟩
    have hval (r : M) (_ : r ∈ k) : algebraMap M E r ∈ valRing A v := by
      change A.abs v (algebraMap M E r) ≤ 1
      by_cases hr : r = 0
      · simp [hr]
      exact (ground_unit A hv hr).le
    obtain ⟨q,hq,hq'⟩ := ht' _ hval
    exact ⟨q.y,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq),
      (frame_le hx A q hs hb hd hq').trans (le_add_of_nonneg_right hδ.le)⟩
  have hi : Integrable (fun v => g v - A.log s v) A.D.μ := hg.sub (A.log_integrable s)
  rw [integral_sub hi hl,integral_sub hg (A.log_integrable s),A.formula,sub_zero] at he
  unfold ht
  rw [← integral_sub (LinearSystem.integrable A hb) (LinearSystem.integrable A ha)]
  exact sub_nonpos.mp he

end LocalFrame

section GeneratedBound
open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Marked Charts Joint Adelic LinearSystem Sequences

variable {M E I R T U W : Type} [Field M] [Field E] [Algebra M E]
  [CharZero M] [CharZero E] [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)
  [Fintype R] [Fintype T] [Fintype U] [Fintype W]
  {a : R → E} {b : T → E} {c : U → E} {d : W → E} {s : E}
  {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (φ : E →+* Q u)

/-- Evaluate four generating families with any representatives.
The first two specify the difference of projective heights. The other
two give a local equation in primitive coordinates, counted only once. -/
def GeneratedBound (H : ι → ℝ) (a : R → E) (b : T → E) (c : U → E) (d : W → E) :=
  ∀ (p : R → ι → ℚ) (q : T → ι → ℚ) (r : U → ι → ℚ) (t : W → ι → ℚ),
    (∀ i, Ultrafield.mk (p i) = φ (a i)) → (∀ i, Ultrafield.mk (q i) = φ (b i)) →
    (∀ i, Ultrafield.mk (r i) = φ (c i)) → (∀ i, Ultrafield.mk (t i) = φ (d i)) →
    ∃ h n : ℝ,
      Tendsto (fun i => (projectiveHeight (fun j => q j i) -
        projectiveHeight (fun j => p j i)) / H i) u (𝓝 h) ∧
      Tendsto (fun i => (∑ᶠ v : Place ℚ, v.weight *
        once v (logMax v.abv (fun j => r j i) - logMax v.abv (fun j => t j i))) / H i)
        u (𝓝 n) ∧ h ≤ n

omit [CharZero E] [Fintype R] in
private lemma lift_ne {L : Type} [Field L] (e : L →+* E)
    {a' : R → L} (h : a ≠ 0) (he : ∀ i, e (a' i) = a i) : a' ≠ 0 := by
  intro h0
  exact h (funext fun i => by rw [← he,h0,Pi.zero_apply,map_zero,Pi.zero_apply])

/-- The valuation criterion for a rational generic point of a variety over
the small field. Only one countable system and one measure are used. -/
theorem generated (hh : Tendsto H u atTop)
    (hg : ∀ y, φ y ∈ Ultrafield.bddHeight hh)
    (hm : ∀ m, φ (algebraMap M E m) ∈ k hh)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0)
    (h : Covers hx a b c d s) :
    GeneratedBound φ H a b c d := by
  obtain ⟨N,L,hN,hL,y,hy,a',b',c',d',s',ea,eb,ec,ed,es,hh'⟩ :=
    descend_cover hx a b c d h
  let ψ := φ.comp L.val.toRingHom
  have := countableField L
  have hψ : ∀ z, ∃ C, ∀ᶠ i in u, height ((ψ z).rep i) ≤ C * H i :=
    fun z => Ultrafield.mem_bddHeight.mp (hg z.val)
  obtain ⟨A⟩ := Adelic.ordinary hh ψ hψ
  have ha' := lift_ne L.val.toRingHom ha ea
  have hb' := lift_ne L.val.toRingHom hb eb
  have hc' := lift_ne L.val.toRingHom hc ec
  have hd' := lift_ne L.val.toRingHom hd ed
  have hs' := (map_ne_zero L.val).mp (es.trans_ne hs)
  have he := bound hy A hψ (fun r => hm r.val) ha' hb' hc' hd' hs' hh'
  intro p q r t hp hq hr ht
  have hp' (i) : Ultrafield.mk (p i) = ψ (a' i) := (hp i).trans (congrArg φ (ea i).symm)
  have hq' (i) : Ultrafield.mk (q i) = ψ (b' i) := (hq i).trans (congrArg φ (eb i).symm)
  have hr' (i) : Ultrafield.mk (r i) = ψ (c' i) := (hr i).trans (congrArg φ (ec i).symm)
  have ht' (i) : Ultrafield.mk (t i) = ψ (d' i) := (ht i).trans (congrArg φ (ed i).symm)
  exact ⟨_,_,((height_lim A hb' hq').sub (height_lim A ha' hp')).congr fun i =>
    (sub_div ..).symm, count_lim A hc' hd' hr' ht', he⟩

end GeneratedBound

section LogCover
open Filter Topology CategoryTheory AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open Marked Charts

variable {M R T U W : Type} [Field M] [CharZero M] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp M} [IsProper π] {D : Set X}
  {A C : X.Line} {a : R → X.Raw} {b : T → X.Raw} {c : U → X.Raw} {d : W → X.Raw}

omit [CharZero M] in
/-- A proper variety has a centre for every valuation ring containing the
constants. Only inclusion of the corresponding local ring will be needed. -/
lemma centre (O : ValuationSubring X.Fn) (h : ∀ r, π.spFn r ∈ O) :
    ∃ y : X, X.fnLocal y ≤ O.toSubring := by
  obtain ⟨z,hz⟩ := π.extends_ptFn O h
  have he : (algebraMap O X.Fn).comp z.evalOs = X.toFn z.support := by
    apply X.ptOs_map_injective
    rw [← Scheme.pt.map_map,z.ptOs_map_evalOs,hz,X.map_toFn]
  refine ⟨z.support,?_⟩
  rintro _ ⟨a,rfl⟩
  rw [← he]
  exact (z.evalOs a).property

lemma coordinates_ne_zero (h : A.Generates a) : X.atGen ∘ a ≠ 0 := by
  obtain ⟨i,hi⟩ := h.exists_isUnit (genericPoint X)
  exact fun e => (h.reg i _).atGen_ne_zero hi (congrFun e i)

private lemma divide_frame {g h : X.Raw} {y : X}
    (hg : A.RegAt y g) (hh : A.RegAt y h) (hu : IsUnit (h y)) :
    X.atGen g / X.atGen h ∈ X.fnLocal y := by
  have he : X.atGen g / X.atGen h = X.toFn y (g y) / X.toFn y (h y) := by
    rw [hg.toFn,hh.toFn,mul_div_mul_left _ _ (A.coeff_ne_zero y)]
  rw [he,div_eq_mul_inv]
  exact mul_mem (X.toFn_mem ..) (X.toFn_inv_mem hu)

private lemma divide_boundary {g h : X.Raw} {y : X} {z : X.Os y}
    (hg : C.RegAt y g) (hh : C.RegAt y h) (hu : IsUnit (h y))
    (hz : X.toFn y z ≠ 0) (hd : z ∣ g y) :
    X.atGen g / (X.atGen h * X.toFn y z) ∈ X.fnLocal y := by
  have he : X.atGen g / X.atGen h = X.toFn y (g y) / X.toFn y (h y) := by
    rw [hg.toFn,hh.toFn,mul_div_mul_left _ _ (C.coeff_ne_zero y)]
  obtain ⟨u,hu'⟩ := hd
  rw [← div_div,he,hu',map_mul,div_right_comm,mul_div_cancel_left₀ _ hz,div_eq_mul_inv]
  exact mul_mem (X.toFn_mem ..) (X.toFn_inv_mem hu)

/-- At the generic point of X the product is the canonical section of D
times the chosen generators of C(−D). -/
def cuts (D : Set X) (d : W → X.Raw) : W → X.Fn :=
  fun j => X.atGen (d j * boundarySection D)

omit [CharZero M] [IsProper π] in
lemma cuts_ne_zero (snc : SNC π D) (hd : (C / boundaryLine D).Generates d) :
    cuts D d ≠ 0 := by
  let y := genericPoint X
  obtain ⟨j,hj⟩ := hd.exists_isUnit y
  have hg : y ∉ D := ArithmeticJacobian.Bridge.generic_avoid snc.isClosed
    (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  have hu : IsUnit (boundarySection D y) :=
    (isUnit_boundarySection snc.isClosed snc.isCartier).mpr hg
  exact fun he => ((hd.reg j y).mul ((cuts_boundary snc.isCartier).reg y)).atGen_ne_zero
    (hj.mul hu) (congrFun he j)

variable [Fintype T] [Fintype W]

omit [CharZero M] in
/-- From the scheme-theoretic SNC hypothesis to the valuation criterion.
The coefficient field is arbitrary. No finite-presentation witnesses are
required of the caller beyond the generating sections of the bundles. -/
theorem snc_cover [CharZero X.Fn] (snc : SNC π D)
    (ha : A.Generates a) (hb : (A * logCanonical π D).Generates b)
    (hc : C.Generates c) (hd : (C / boundaryLine D).Generates d) :
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (x : Fin n → X.Fn) (hx : IsTranscendenceBasis M x) (s : X.Fn),
      s ≠ 0 ∧ Covers hx (X.atGen ∘ a) (X.atGen ∘ b) (X.atGen ∘ c) (cuts D d) s := by
  let := π.spFn.toAlgebra
  obtain ⟨n,B,t,hn,ht,hdet⟩ := chartGeneratorThm snc
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis M X.Fn
  let e := B.indexEquiv (kaehlerBasis hS)
  have hx := hS.comp_equiv e
  let s := t * B.det (kaehlerBasis hx)
  have hs : s ≠ 0 := mul_ne_zero ht (B.isUnit_det _).ne_zero
  refine ⟨n,_,hx,s,hs,fun O hO => ?_⟩
  obtain ⟨y,hy⟩ := centre (π := π) O hO
  obtain ⟨z,hz⟩ := snc.exists_logChart y (hn y)
  obtain ⟨g,hg,he⟩ := hdet y z hz
  have he' : X.atGen g.val = s * relative hx (X.toFn y ∘ z) := by
    rw [he, B.det.eq_smul_basis_det (kaehlerBasis hx),AlternatingMap.smul_apply,smul_eq_mul]
    exact (mul_assoc ..).symm
  have hne : relative hx (X.toFn y ∘ z) ≠ 0 :=
    right_ne_zero_of_mul ((he'.symm.trans_ne (X.atGen_unit_ne_zero g)))
  obtain ⟨i,hi⟩ := ha.exists_isUnit y
  obtain ⟨j,hj⟩ := hc.exists_isUnit y
  let q : Witness hx (X.atGen ∘ a) (X.atGen ∘ c) :=
    ⟨⟨X.toFn y ∘ z,hne⟩,i,j,(ha.reg i y).atGen_ne_zero hi,(hc.reg j y).atGen_ne_zero hj⟩
  refine ⟨q,(tests_iff ..).mpr ⟨fun r => hy (X.toFn_mem ..),fun l => hy ?_,fun r l => hy ?_⟩⟩
  · have h := divide_frame (hb.reg l y) ((ha.reg i y).mul hg)
      (hi.mul (Pi.isUnit_iff.mp g.isUnit y))
    rw [map_mul,he'] at h
    exact h
  · have hr : C.RegAt y (d l * boundarySection D) := by
      have h := (hd.reg l y).mul ((cuts_boundary snc.isCartier).reg y)
      rwa [div_mul_cancel] at h
    apply divide_boundary hr (hc.reg j y) hj (hz.toFn_ne_zero r)
    exact dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem z (Finset.mem_univ r)).trans (hz.associated snc.isCartier).symm.dvd) _

end LogCover

section SmallRational
open Filter Topology CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open Adelic Sequences

variable {M R T U W : Type} [Field M] [CharZero M] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp M} {D : Set X}
  {A C : X.Line} {a : R → X.Raw} {b : T → X.Raw} {c : U → X.Raw} {d : W → X.Raw}
  {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (z : X.pt (Global.L (Adelic.Rational ι) hh)) (hz : z.support = genericPoint X)

def evaluation : X.Fn →+* Q u := (Ultrafield.bddHeight hh).subtype.comp (z.evalFn hz)

/-- Proposition 5.2 in any two presentations by generators. The bounded
height condition on the function field is built into L. -/
theorem rational [IsProper π] (snc : SNC π D)
    (hm : ∀ m, (evaluation hh z hz) (π.spFn m) ∈ k hh)
    [Fintype R] [Fintype T] [Fintype U] [Fintype W]
    (ha : A.Generates a) (hb : (A * logCanonical π D).Generates b)
    (hc : C.Generates c) (hd : (C / boundaryLine D).Generates d) :
    GeneratedBound (evaluation hh z hz) H (X.atGen ∘ a) (X.atGen ∘ b)
      (X.atGen ∘ c) (cuts D d) := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨n,x,hx,s,hs,h⟩ := snc_cover snc ha hb hc hd
  exact generated hx _ hh (fun y => (z.evalFn hz y).property) hm
    (coordinates_ne_zero ha) (coordinates_ne_zero hb) (coordinates_ne_zero hc)
    (cuts_ne_zero snc hd) hs h

/-- Projectivity supplies all four families. The same auxiliary ample
power can be used for the two denominators. -/
theorem projective [IsProjective π] (snc : SNC π D)
    (hm : ∀ m, (evaluation hh z hz) (π.spFn m) ∈ k hh) :
    ∃ (A : X.Line) (R T W : Type) (_ : Fintype R) (_ : Fintype T) (_ : Fintype W)
      (a : R → X.Raw) (b : T → X.Raw) (d : W → X.Raw),
      A.Generates a ∧ (A * logCanonical π D).Generates b ∧
      (A / boundaryLine D).Generates d ∧
      GeneratedBound (evaluation hh z hz) H (X.atGen ∘ a) (X.atGen ∘ b)
        (X.atGen ∘ a) (cuts D d) := by
  have := IsProjective.isProper π
  obtain ⟨L,hL⟩ := IsProjective.exists_isAmple π
  have := hL.compactSpace
  obtain ⟨n,ga,gb,gd⟩ := (hL.eventually_globallyGenerated.and
    ((hL.eventually_globallyGenerated_mul (logCanonical π D)).and
      (hL.eventually_globallyGenerated_mul (boundaryLine D)⁻¹))).exists
  obtain ⟨R,_,a,ha⟩ := ga.exists_generates
  obtain ⟨T,_,b,hb⟩ := gb.exists_generates
  obtain ⟨W,_,d,hd⟩ := gd.exists_generates
  let := Fintype.ofFinite R
  let := Fintype.ofFinite T
  let := Fintype.ofFinite W
  rw [← div_eq_mul_inv] at hd
  exact ⟨L^n,R,T,W,inferInstance,inferInstance,inferInstance,a,b,d,ha,hb,hd,
    rational hh z hz snc hm ha hb ha hd⟩

end SmallRational

end VojtaGVF.SmallField
