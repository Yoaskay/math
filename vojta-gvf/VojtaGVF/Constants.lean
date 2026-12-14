module

public import VojtaGVF.IntrinsicBound
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry

section Geometric
open Filter Topology Module CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Arith
namespace VojtaGVF.Intrinsic
open Global Adelic SmallField

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (K : Type) [Field K] [NumberField K]
  {X Y : Scheme.{0}} (π : X ⟶ Sp ℚ) [IsProjective π] (z : X.pt (L (Rational ι) hh))

theorem extend_height [Fintype I] (a : I → X.Raw) :
    secHeight (z.map (extend hh K)) a = secHeight z a := by
  have h := represented hh (x := (z.map (extend hh K)).eval ∘ a)
    (X := fun n i => algebraMap ℚ K (atStage hh (z.eval ∘ a) n i)) (fun i => by
      rw [Function.comp_apply,Scheme.pt.eval_map]
      exact extend_mk hh K (z.eval (a i)))
  simp only [projectiveHeight_map] at h
  exact tendsto_nhds_unique h (raw_limit hh (z.eval ∘ a))

theorem extend_line (T : X.Line) :
    lineHeight (z.map (extend hh K)) (constants hh π _) T =
      lineHeight z (constants hh π z) T := by
  obtain ⟨B,I,J,_,_,a,b,ha,hb⟩ := presentation π T
  rw [lineHeight_eq _ (constants hh π _) ha hb,lineHeight_eq z (constants hh π z) ha hb,
    extend_height,extend_height]

include π in
/-- No ramification term survives normalization when the field is fixed. -/
theorem extend_count {D : Set X} (e : Equations D) (hz : z.support ∉ D) :
    reduced (z.map (extend hh K)) D = reduced z D := by
  let s {U : Type} (a : U → X.Raw) := atStage hh (z.eval ∘ a)
  let t {U : Type} (a : U → X.Raw) (n : ι) := algebraMap ℚ K ∘ s a n
  have h₁ := count_limit z (constants hh π z) e hz (x := s e.a) (y := s e.b)
    (fun _ => Ultrafield.mk_rep _) (fun _ => Ultrafield.mk_rep _)
  have he (a : X.Raw) : Ultrafield.mk (fun i => algebraMap ℚ K ((z.eval a).val.rep i)) =
      ((z.map (extend hh K)).eval a).val := by
    rw [Scheme.pt.eval_map]
    exact extend_mk hh K _
  have h₂ := count_limit _ (constants hh π (z.map (extend hh K))) e
    (by rwa [Scheme.pt.support_map]) (x := t e.a) (y := t e.b)
    (fun i => he _) (fun j => he _)
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto h₂ h₁ ?_
    filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (Stage.change_total K _ _).1 hn
  · let δ := Real.log |NumberField.discr K| / (finrank ℚ K : ℝ)
    have h₃ := h₂.add (hh.const_div_atTop δ)
    rw [add_zero] at h₃
    refine le_of_tendsto_of_tendsto h₁ h₃ ?_
    filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Stage.change_total K _ _).2 hn

variable (ρ : Y ⟶ Sp K) [IsProjective ρ] (f : Y ⟶ X)
  (y : Y.pt (L (fun _ => K) hh)) (hy : f.pt y = z.map (extend hh K))

include π ρ hy in
/-- The components may be defined only after passing to the number field K. -/
theorem components {D : Set X} (e : Equations D) (hz : z.support ∉ D)
    (s : Finset I) (Z : I → Set Y) (eqs : ∀ i ∈ s, Nonempty (Equations (Z i)))
    (h : f ⁻¹' D = ⋃ i ∈ s, Z i) :
    reduced z D ≤ ∑ i ∈ s, reduced y (Z i) := by
  have hx : (f.pt y).support ∉ D := by rwa [hy,Scheme.pt.support_map]
  have hy' : y.support ∉ f ⁻¹' D := by rwa [Scheme.pt.support_pt] at hx
  have hu := finite_union y (constants hh ρ y) s Z eqs (by rwa [← h])
  rw [← extend_count hh K π z e hz,← hy,← pull_reduced y (constants hh ρ y)
    f (constants hh π _) e hx]
  exact (reduced_le y (constants hh ρ y) (e.pull f) hu.1.some (by rwa [← h]) h.le).trans hu.2

end VojtaGVF.Intrinsic

end Geometric

/-! Existence of equations and functoriality for arbitrary closed sets. -/
section Equations
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence
namespace VojtaGVF.Intrinsic
open Sequences Global

variable {M I J B C : Type} [Field M] {X Y : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProjective π] {A T P : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {c : B → X.Raw} {d : C → X.Raw}
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (z : X.pt (L F hh)) [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)

variable {D : Set X}

variable (π) in
include π in
/-- Every closed set is cut out by finitely many sections of a common
globally generated line bundle. -/
theorem equations (hD : IsClosed D) : Nonempty (Equations D) := by
  classical
  obtain ⟨P,hP⟩ := IsProjective.exists_isAmple π
  have := hP.compactSpace
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := {}
  let U : X.Opens := ⟨Dᶜ,hD.isOpen_compl⟩
  choose V hv _ hsub h using fun x : U =>
    hP.exists_eventually_unitOpen 1 (U := U) x.property
  have hc := TopologicalSpace.NoetherianSpace.isCompact (U : Set X)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x => (V x : Set X)) (fun x => (V x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hv _⟩)
  obtain ⟨n,ha,hn⟩ := (hP.eventually_globallyGenerated.and
    ((eventually_all_finset s).mpr fun x _ => h x)).exists
  obtain ⟨I,_,a,ha⟩ := ha.exists_generates
  let := Fintype.ofFinite I
  choose b hb he using fun j : s => hn j.val j.property
  have hb' (i : s) : (P ^ n).Reg (b i) := by simpa using hb i
  refine ⟨⟨P ^ n,I,s,a,b,ha,hb',?_⟩⟩
  ext x
  change (¬∃ i, IsUnit (b i x)) ↔ x ∈ D
  constructor
  · intro hx
    by_contra h'
    obtain ⟨i,hi,hv⟩ := Set.mem_iUnion₂.mp (hs h')
    apply hx
    exact ⟨⟨i,hi⟩,(hb' _).mem_unitOpen.mp (by rw [he]; exact hv)⟩
  · rintro hx ⟨i,hi⟩
    have hv := (hb' i).mem_unitOpen.mpr hi
    rw [he] at hv
    exact hsub _ hv hx

include hm in
theorem closed_mono {S : Set X} (hD : IsClosed D) (hS : IsClosed S) (hz : z.support ∉ S)
    (h : D ⊆ S) : reduced z D ≤ reduced z S :=
  reduced_le z hm (equations π hD).some (equations π hS).some hz h

include hm in
theorem closed_pullback {N : Type} [Field N] {ρ : Y ⟶ Sp N} [IsProjective ρ] (f : X ⟶ Y)
    (hn : ∀ r, ((ρ.pt (f.pt z)).toRingHom r).val ∈ small hh)
    {Z : Set Y} (hZ : IsClosed Z) (hz : (f.pt z).support ∉ Z) :
    reduced z (f ⁻¹' Z) = reduced (f.pt z) Z :=
  pull_reduced z hm f hn (equations ρ hZ).some hz

end VojtaGVF.Intrinsic

end Equations

section BasePoint
open Filter Topology Module CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Arith
namespace VojtaGVF.Intrinsic
open Global Adelic SmallField

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (K : Type) [Field K] [NumberField K]
  {X Y : Scheme.{0}} (π : X ⟶ Sp ℚ) [IsProjective π] (z : X.pt (L (Rational ι) hh))

def diagonal : K →+* L (fun _ => K) hh := by
  let g := (Ultrafield.mk (u := u) (F := fun _ => K)).comp (Pi.constRingHom ι K)
  refine g.codRestrict _ fun x => Ultrafield.mk_mem_bddHeight.mpr ⟨height x,?_⟩
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with i hi
  exact le_mul_of_one_le_right (height_nonneg x) hi

variable (ρ : Y ⟶ Sp K) (f : Y ⟶ X)
  (pb : IsPullback f ρ π (Sp.map (algebraMap ℚ K)))

include pb in
omit [IsProjective π] in
theorem base_point : ∃ y : Y.pt (L (fun _ => K) hh),
    f.pt y = z.map (extend hh K) ∧ ρ.pt y = Sp.pt (diagonal hh K) := by
  let x := z.map (extend hh K)
  let t := Sp.pt (diagonal hh K)
  have he : π.pt x = (Sp.map (algebraMap ℚ K)).pt t := by
    rw [Sp.map_pt,← Sp.pt_toRingHom (π.pt x)]
    exact congrArg Sp.pt (Subsingleton.elim _ _)
  have h : x.hom ≫ π = t.hom ≫ Sp.map (algebraMap ℚ K) := congrArg Scheme.pt.hom he
  exact ⟨⟨pb.lift _ _ h⟩,Scheme.pt.ext (pb.lift_fst _ _ h),Scheme.pt.ext (pb.lift_snd _ _ h)⟩

include pb in
omit [IsProjective π] in
theorem base_unique {y y' : Y.pt (L (fun _ => K) hh)}
    (hy : f.pt y = f.pt y') (hy' : ρ.pt y = ρ.pt y') : y = y' :=
  Scheme.pt.ext (pb.hom_ext (congrArg Scheme.pt.hom hy) (congrArg Scheme.pt.hom hy'))

/-- Any fixed field of definition for the geometric components can be
used in the upper bound, including a ramified number field. -/
theorem component_bound [IsProjective ρ] (pb : IsPullback f ρ π (Sp.map (algebraMap ℚ K)))
    {D : Set X} (hD : IsClosed D) (hz : z.support ∉ D) (s : Finset I) (Z : I → Set Y)
    (hc : ∀ i ∈ s, IsClosed (Z i)) (h : f ⁻¹' D = ⋃ i ∈ s, Z i) :
    ∃ y : Y.pt (L (fun _ => K) hh), f.pt y = z.map (extend hh K) ∧
      ρ.pt y = Sp.pt (diagonal hh K) ∧ reduced z D ≤ ∑ i ∈ s, reduced y (Z i) := by
  obtain ⟨y,hy,hy'⟩ := base_point hh K π z ρ f pb
  exact ⟨y,hy,hy',components hh K π z ρ f y hy (equations π hD).some hz s Z
    (fun i hi => equations ρ (hc i hi)) h⟩

end VojtaGVF.Intrinsic

end BasePoint

/-! The coordinates of a bounded-height sequence in a fixed number
field are bounded-height rational sequences in any rational basis. -/
section Constants
open Filter Topology Module
open OAI.NumberTheory.Transcendence.Arith
namespace VojtaGVF.Constants
open Global Adelic Intrinsic

variable {ι J : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  {K : Type} [Field K] [NumberField K] [Fintype J] (b : Basis J ℚ K)

lemma trace_mem {x : ι → K}
    (hx : Ultrafield.mk (F := fun _ => K) x ∈ Ultrafield.bddHeight hh) :
    Ultrafield.mk (F := Rational ι) (fun i => Algebra.trace ℚ K (x i)) ∈
      Ultrafield.bddHeight hh := by
  let B := AlgebraicClosure ℚ
  let S := Ultrafield.bddHeight (F := fun _ => B) hh
  obtain ⟨c,hc⟩ := Ultrafield.mk_mem_bddHeight.mp hx
  have hb : Ultrafield.mk (F := fun _ => B) (fun i =>
      algebraMap ℚ B (Algebra.trace ℚ K (x i))) ∈ S := by
    have he : (fun i => algebraMap ℚ B (Algebra.trace ℚ K (x i))) =
        ∑ σ : K →ₐ[ℚ] B, (fun i => σ (x i)) := by
      ext i
      rw [Finset.sum_apply,trace_eq_sum_embeddings]
    rw [he,map_sum]
    refine S.sum_mem fun σ _ => Ultrafield.mk_mem_bddHeight.mpr ⟨c,?_⟩
    filter_upwards [hc] with i hi
    rwa [height_map]
  obtain ⟨c',hc'⟩ := Ultrafield.mk_mem_bddHeight.mp hb
  refine Ultrafield.mk_mem_bddHeight.mpr ⟨c',?_⟩
  filter_upwards [hc'] with i hi
  rwa [height_map] at hi

lemma coefficient_mem (x : L (fun _ => K) hh) (j : J) :
    Ultrafield.mk (F := Rational ι) (fun i => b.repr (x.val.rep i) j) ∈
      Ultrafield.bddHeight hh := by
  classical
  have he (i : ι) : b.repr (x.val.rep i) j =
      Algebra.trace ℚ K (x.val.rep i * b.traceDual j) := by
    rw [← Algebra.traceForm_apply,← Basis.traceDual_repr_apply,Basis.traceDual_traceDual]
  simp_rw [he]
  apply trace_mem
  change Ultrafield.mk (x.val.rep * (fun _ => b.traceDual j)) ∈ _
  rw [map_mul,Ultrafield.mk_rep]
  exact Subfield.mul_mem _ x.property (diagonal hh K (b.traceDual j)).property

/-- The sum with rational sequence coefficients can be evaluated term by term. -/
lemma combination (c : J → L (Rational ι) hh) :
    (∑ j, extend hh K (c j) * diagonal hh K (b j)).val =
      Ultrafield.mk (F := fun _ => K) (fun i => ∑ j, (c j).val.rep i • b j) := by
  let S := Ultrafield.bddHeight (F := fun _ => K) hh
  let r := fun j i => algebraMap ℚ K ((c j).val.rep i)
  let t := fun j (_ : ι) => b j
  have he : (fun i => ∑ j, (c j).val.rep i • b j) = ∑ j, r j * t j := by
    ext i
    simp only [Finset.sum_apply,Pi.mul_apply,r,t,Algebra.smul_def]
  change S.subtype (∑ j, extend hh K (c j) * diagonal hh K (b j)) = _
  rw [he,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul]
  exact congrArg (· * (diagonal hh K (b j)).val) (extend_mk hh K (c j)).symm

/-- Any ℚ-basis remains a basis over L. In particular L(K) is exactly KL. -/
theorem basis :
    letI := (extend hh K).toAlgebra
    ∃ B : Basis J (L (Rational ι) hh) (L (fun _ => K) hh),
      ∀ j, B j = diagonal hh K (b j) := by
  let := (extend hh K).toAlgebra
  let v : J → L (fun _ => K) hh := fun j => diagonal hh K (b j)
  have hi : LinearIndependent (L (Rational ι) hh) v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    have hz := combination hh b c
    simp only [Algebra.smul_def] at hc
    change ∑ i, extend hh K (c i) * diagonal hh K (b i) = 0 at hc
    rw [hc] at hz
    apply Subtype.ext
    rw [← Ultrafield.mk_rep (c j).val]
    exact Ultrafield.mk_eq_zero.mpr ((Ultrafield.mk_eq_zero.mp hz.symm).mono fun i h =>
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => (c j).val.rep i) h j)
  have hs : ⊤ ≤ Submodule.span (L (Rational ι) hh) (Set.range v) := by
    intro x _
    let c : J → L (Rational ι) hh := fun j => ⟨_,coefficient_mem hh b x j⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c,?_⟩
    simp only [Algebra.smul_def]
    apply Subtype.ext
    refine (combination hh b c).trans ?_
    refine (Ultrafield.mk_eq_mk.mpr ?_).trans (Ultrafield.mk_rep x.val)
    have h (j) : ∀ᶠ i in u, (c j).val.rep i = b.repr (x.val.rep i) j :=
      Ultrafield.mk_eq_mk.mp (Ultrafield.mk_rep (c j).val)
    filter_upwards [eventually_all.mpr h] with i hi
    simp only [hi,b.sum_repr]
  exact ⟨Basis.mk hi hs,fun j => Basis.mk_apply _ _ j⟩

private lemma join_of_basis {R S D : Type} [Field R] [Field S] [Field D]
    (i : R →+* D) (j : S →+* D) (b : J → S)
    (h : letI := i.toAlgebra
         ∃ B : Basis J R D, ∀ k, B k = j (b k)) :
    i.fieldRange ⊔ j.fieldRange = ⊤ := by
  let := i.toAlgebra
  obtain ⟨B,hB⟩ := h
  let T := i.fieldRange ⊔ j.fieldRange
  have hl : i.fieldRange ≤ T := le_sup_left
  have hr : j.fieldRange ≤ T := le_sup_right
  refine top_unique fun x _ => ?_
  rw [← B.sum_repr x]
  refine T.sum_mem fun k _ => ?_
  rw [Algebra.smul_def,hB k]
  exact T.mul_mem (hl (i.mem_fieldRange_self _)) (hr (j.mem_fieldRange_self _))

theorem compositum (K : Type) [Field K] [NumberField K] :
    (extend hh K).fieldRange ⊔ (diagonal hh K).fieldRange = ⊤ :=
  join_of_basis _ _ _ (basis hh (finBasis ℚ K))

theorem tuple_height (K : Type) [Field K] [NumberField K] (a : J → L (Rational ι) hh) :
    h hh (extend hh K ∘ a) = h hh a := by
  by_cases hn : a = 0
  · exact ((bot_iff _ _).mpr (by simp [hn])).trans ((bot_iff _ _).mpr hn).symm
  have hne : extend hh K ∘ a ≠ 0 := fun he =>
    hn (funext fun i => (map_eq_zero _).mp (congrFun he i))
  have ht := represented hh (x := extend hh K ∘ a) (X := fun i j =>
    algebraMap ℚ K (atStage hh a i j)) (fun j => extend_mk hh K (a j))
  simp only [projectiveHeight_map] at ht
  rw [of_ne hh hne,of_ne hh hn,tendsto_nhds_unique ht (raw_limit hh a)]

end VojtaGVF.Constants

end Constants
