module

public import VojtaGVF.Realization
public import Mathlib.Analysis.Normed.Group.Quotient

/-! The algebra of bounded sections on the whole ultrafilter fibre.
Its quotient norm comes from `Ideal.Quotient`. The spectrum uses pointwise
convergence on *all* sections, including those outside the diagonal field. -/

@[expose] public section
noncomputable section
open Filter Topology
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
namespace VojtaGVF.Bounded

variable {I D : Type} [Nonempty I] {K : I → Type} [∀ i, Field (K i)]
  (v : ∀ i, AbsoluteValue (K i) ℝ) (Y : D → Ultrafilter I)

scoped instance closed_vanishing : IsClosed (vanishing v Y : Set (bounded v)) := by
  have h : (vanishing v Y : Set (bounded v)) =
      ⋂ d, {x : bounded v | ‖specialize v (Y d) x‖ = 0} := by
    ext x
    simp only [SetLike.mem_coe, vanishing, Ideal.mem_iInf, Set.mem_iInter,
      Set.mem_ofPred_eq, norm_specialize]
    rfl
  rw [h]
  refine isClosed_iInter fun d => isClosed_eq (Continuous.norm ?_) continuous_const
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  simp only [dist_eq_norm, ← map_sub, norm_specialize, NNReal.coe_one, one_mul]
  exact (point v (Y d)).prop _ _ (component_le _)

theorem complete_restricted [CompleteSpace (bounded v)] :
    CompleteSpace (Restricted v Y) := by infer_instance

theorem eval_le (d : D) (x : Restricted v Y) : ‖evaluate v Y d x‖ ≤ ‖x‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, rfl, ha⟩ := Ideal.Quotient.norm_mk_lt x hε
  rw [show Ideal.Quotient.mk _ a = restrict v Y a from rfl,
    evaluate_restrict, norm_specialize]
  exact ((point v (Y d)).prop a _ (component_le a)).trans ha.le

/-- A bound on the family gives the same bound for the quotient norm.
For each slack ε, cut down one lift by a clopen idempotent. -/
theorem norm_le_of_eval (x : Restricted v Y) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ d, ‖evaluate v Y d x‖ ≤ C) : ‖x‖ ≤ C := by
  classical
  obtain ⟨a, rfl⟩ := (show Function.Surjective (restrict v Y) from
    Ideal.Quotient.mk_surjective) x
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let s := {i | v i (a.val i) ≤ C + ε}
  have he : restrict v Y a = restrict v Y (idemp v s * a) := by
    apply ext_restricted
    intro d
    specialize h d
    rw [evaluate_restrict, norm_specialize] at h
    have hs : s ∈ Y d := (value_lim a (Y d)).eventually (ge_mem_nhds
      (h.trans_lt (lt_add_of_pos_right _ hε)))
    filter_upwards [hs] with i hi
    simp [show i ∈ s from hi]
  rw [he]
  refine (Ideal.Quotient.norm_mk_le _ _).trans (sup_le _ fun i => ?_)
  by_cases hi : i ∈ s
  · simpa [hi] using (show v i (a.val i) ≤ C + ε from hi)
  · simp [hi, add_nonneg hC hε.le]

theorem norm_max [Nonempty D] [TopologicalSpace D] [CompactSpace D]
    (hY : Continuous Y) (x : Restricted v Y) : ∃ d, ‖evaluate v Y d x‖ = ‖x‖ := by
  have hc : Continuous fun d => ‖evaluate v Y d x‖ := by
    obtain ⟨a, rfl⟩ := (show Function.Surjective (restrict v Y) from
      Ideal.Quotient.mk_surjective) x
    simp only [evaluate_restrict, norm_specialize]
    exact (continuous_value a).comp hY
  obtain ⟨d, -, hd⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  exact ⟨d, le_antisymm (eval_le v Y d x)
    (norm_le_of_eval v Y x (norm_nonneg _) fun _ => hd (Set.mem_univ _))⟩

/-- The Berkovich spectrum of the quotient, with the quotient norm. -/
def SectionSpectrum :=
  {p : MulRingSeminorm (Restricted v Y) // ∀ x, p x ≤ ‖x‖}

variable {v Y}

def sectionEv (p : SectionSpectrum v Y) : Restricted v Y → ℝ := p.val

instance : TopologicalSpace (SectionSpectrum v Y) :=
  TopologicalSpace.induced sectionEv inferInstance

instance : T2Space (SectionSpectrum v Y) :=
  (show Topology.IsEmbedding (sectionEv (v := v) (Y := Y)) from
    ⟨⟨rfl⟩, fun _ _ h => Subtype.ext (MulRingSeminorm.ext (congrFun h))⟩).t2Space

variable (v Y)

def sectionPoint (d : D) : SectionSpectrum v Y where
  val :=
    { toFun := fun x => ‖evaluate v Y d x‖
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, norm_mul]
      add_le' := fun x y => by rw [RingHom.map_add]; exact norm_add_le _ _
      neg' := fun x => by rw [RingHom.map_neg, norm_neg] }
  property := eval_le v Y d

theorem continuous_sectionPoint [TopologicalSpace D] (hY : Continuous Y) :
    Continuous (sectionPoint v Y) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun x => ?_
  obtain ⟨a, rfl⟩ := (show Function.Surjective (restrict v Y) from
    Ideal.Quotient.mk_surjective) x
  change Continuous fun d => ‖evaluate v Y d (restrict v Y a)‖
  simp only [evaluate_restrict, norm_specialize]
  exact (continuous_value a).comp hY

def pull (p : SectionSpectrum v Y) : Spectrum v where
  val :=
    { toFun := fun a => p.val (restrict v Y a)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, map_mul]
      add_le' := fun x y => by rw [map_add]; exact map_add_le_add p.val _ _
      neg' := fun x => by rw [map_neg, map_neg_eq_map] }
  property := fun a _ h => (p.prop _).trans
    ((Ideal.Quotient.norm_mk_le _ a).trans (sup_le _ h))

theorem pull_sectionPoint (d : D) :
    pull v Y (sectionPoint v Y d) = point v (Y d) :=
  Subtype.ext (MulRingSeminorm.ext fun x => norm_specialize v (Y d) x)

theorem pull_injective : Function.Injective (pull v Y) := by
  intro p q he
  refine Subtype.ext (MulRingSeminorm.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := (show Function.Surjective (restrict v Y) from
    Ideal.Quotient.mk_surjective) x
  exact congrArg (fun z => ev z a) he

theorem sectionPoint_bijective [TopologicalSpace D] [CompactSpace D] (hY : IsEmbedding Y) :
    Function.Bijective (sectionPoint v Y) := by
  classical
  constructor
  · intro d e h
    apply hY.injective
    apply point_injective v
    rw [← pull_sectionPoint, ← pull_sectionPoint, h]
  · intro p
    obtain ⟨u, hu⟩ := point_surjective v (pull v Y p)
    have hm : u ∈ Set.range Y := by
      by_contra hn
      have ho := (isCompact_range hY.continuous).isClosed.isOpen_compl
      obtain ⟨_, ⟨s, rfl⟩, hs, he⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp
        (ho.mem_nhds (show u ∈ (Set.range Y)ᶜ from hn))
      have hz : restrict v Y (idemp v s) = restrict v Y 0 := by
        apply ext_restricted
        intro d
        have hd : s ∉ Y d := fun h => he h ⟨d, rfl⟩
        filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr hd] with i hi
        simp [show i ∉ s from hi]
      have h1 := (point_idemp (v := v) u s).mpr hs
      rw [hu] at h1
      change p.val (restrict v Y (idemp v s)) = 1 at h1
      rw [hz, map_zero, map_zero] at h1
      exact zero_ne_one h1
    obtain ⟨d, rfl⟩ := hm
    exact ⟨d, pull_injective v Y ((pull_sectionPoint _ _ d).trans hu)⟩

/-- Restricting the algebra to a compact family creates no new points. -/
def sectionHomeomorph [TopologicalSpace D] [CompactSpace D] (hY : IsEmbedding Y) :
    D ≃ₜ SectionSpectrum v Y :=
  (Equiv.ofBijective _ (sectionPoint_bijective v Y hY)).toHomeomorphOfContinuousClosed
    (continuous_sectionPoint v Y hY.continuous)
    (continuous_sectionPoint v Y hY.continuous).isClosedMap

end VojtaGVF.Bounded

namespace VojtaGVF.Adelic.System

open Distribution
open scoped Bounded
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

variable {ι E : Type} {F : ι → Type} [Field E]
  [∀ i, Field (F i)] [∀ i, NumberField (F i)] {u : Ultrafilter ι}
  {H : ι → ℝ} {φ : E →+* Ultrafield u F} (A : System u H φ)

local notation "Y" => (fun b : Fibre u F => Subtype.val b)

theorem section_complete :
    letI := nonempty_site u F
    CompleteSpace (Bounded.Restricted A.components Y) := by
  let := nonempty_site u F
  let : CompleteSpace (bounded A.components) := A.complete
  exact Bounded.complete_restricted _ _

/-- The space used for integration is itself the spectrum of the quotient algebra. -/
def sectionSpectrum :
    letI := nonempty_site u F
    Fibre u F ≃ₜ Bounded.SectionSpectrum A.components Y := by
  letI := nonempty_site u F
  exact Bounded.sectionHomeomorph _ _ IsEmbedding.subtypeVal

theorem section_eval (d : Fibre u F) (x : E) :
    (A.sectionSpectrum d).val (A.sectionMap x) = A.abs d x := rfl

lemma fibre_nonempty (u : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] : Nonempty (Fibre u F) := by
  let g : ι → Site F := fun i => ⟨i, .inf (Classical.arbitrary _)⟩
  have hg : (u.map g).map Sigma.fst = u := by
    rw [Ultrafilter.map_map]
    exact Ultrafilter.map_id _
  exact ⟨⟨u.map g, hg⟩⟩

theorem section_max (x : E) :
    letI := nonempty_site u F
    ∃ d, A.abs d x = ‖A.sectionMap x‖ := by
  let := nonempty_site u F
  let := fibre_nonempty u F
  exact Bounded.norm_max A.components Y continuous_subtype_val (A.sectionMap x)

/-- The quotient norm is also the ultralimit of the supremum at each stage.
The place attaining the supremum need not be chosen in advance. -/
theorem section_limit (a : bounded A.components) :
    letI := nonempty_site u F
    Tendsto (fun i => ⨆ w : Place (F i), A.components ⟨i,w⟩ (a.val ⟨i,w⟩))
      u (𝓝 ‖A.restrictFibre a‖) := by
  let := nonempty_site u F
  let := fibre_nonempty u F
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd⟩ := Bounded.norm_max A.components Y continuous_subtype_val (A.restrictFibre a)
    change ‖Bounded.specialize _ d.val a‖ = _ at hd
    rw [Bounded.norm_specialize] at hd
    have h := (Bounded.value_lim a d.val).eventually (lt_mem_nhds (hc.trans_eq hd.symm))
    have hm : (d.val.map Sigma.fst : Filter ι) = u := by rw [d.prop]
    rw [← hm, Ultrafilter.coe_map, Filter.eventually_map]
    filter_upwards [h] with z hz
    refine lt_of_lt_of_le hz (le_ciSup
       (f := fun w => A.components ⟨z.1,w⟩ (a.val ⟨z.1,w⟩)) ?_ z.2)
    exact ⟨a.prop.choose, Set.forall_mem_range.mpr fun w => a.prop.choose_spec ⟨z.1,w⟩⟩
  · obtain ⟨b, hb, hb'⟩ := exists_between hc
    have h : ∀ᶠ i in u, ∀ w : Place (F i), A.components ⟨i,w⟩ (a.val ⟨i,w⟩) ≤ b := by
      refine Distribution.uniform (p := fun z => A.components z (a.val z) ≤ b) fun d => ?_
      have hv := Bounded.eval_le A.components Y d (A.restrictFibre a)
      change ‖Bounded.specialize _ d.val a‖ ≤ _ at hv
      rw [Bounded.norm_specialize] at hv
      exact (Bounded.value_lim a d.val).eventually (ge_mem_nhds (hv.trans_lt hb))
    filter_upwards [h] with i hi
    let : Nonempty (Place (F i)) := ⟨.inf (Classical.arbitrary _)⟩
    exact (ciSup_le hi).trans_lt hb'

end VojtaGVF.Adelic.System
