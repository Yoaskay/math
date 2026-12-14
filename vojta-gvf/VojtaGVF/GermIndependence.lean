module

public import VojtaGVF.GermField
import VojtaGVF.Spectral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
Appendix C. A transcendence basis selected by the degree test determines
the answer to the same test for every finite tuple of the field of germs.
-/

@[expose] public section
noncomputable section
open Filter Topology IntermediateField
open OAI.NumberTheory.Transcendence.Arith

namespace VojtaGVF.Subsequence
open Relations

section Exchange

variable {I J B L E F : Type} [Field B] [Field L] [Field E] [Field F]
  [Algebra B L] [Algebra B E] [Algebra B F] [Algebra E F] [Algebra L F]
  [leftTower : IsScalarTower B E F] [IsScalarTower B L F]

omit [Field L] in
private lemma exchange {x : I → E} (hx : IsTranscendenceBasis B x) {w : J → F}
    (h : AlgebraicIndependent B (Sum.elim (algebraMap E F ∘ x) w)) :
    AlgebraicIndependent E w := by
  have hi := (AlgebraicIndependent.sumElim_iff.mp (ai_sum_comm.mp h)).2
  let R := Algebra.adjoin B (Set.range x)
  let A := Algebra.adjoin B (Set.range (algebraMap E F ∘ x))
  have hs : R ≤ A.comap (IsScalarTower.toAlgHom B E F) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  let g : R →+* A := ((algebraMap E F).comp R.val.toRingHom).codRestrict A (fun x => hs x.2)
  have hw : AlgebraicIndependent R w :=
    AlgebraicIndependent.of_ringHom_of_comp_eq g (RingHom.id F) hi
      (fun _ _ he => Subtype.ext ((algebraMap E F).injective (congrArg Subtype.val he))) rfl
  have := hx.isAlgebraic
  exact hw.extendScalars E

/-- If a basis stays independent after enlarging the constants in an
ambient field, every tuple independent over the old constants does. -/
theorem independent_over {x : I → E} (hx : IsTranscendenceBasis B x)
    (hi : AlgebraicIndependent L (algebraMap E F ∘ x)) {z : J → E}
    (hz : AlgebraicIndependent B z) :
    AlgebraicIndependent L (algebraMap E F ∘ z) := by
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis B L
  have hw := exchange hx (ht.1.sumElim_comp hi)
  exact exchange ht (hz.sumElim_comp hw)

end Exchange

variable {I J T E : Type} [Field E] {ρ : E →+* G} {H : ℕ → ℝ}

/-- Restrict germs to an ordinary subsequence. This is generally not
injective on the ring of germs. It is injective on each subfield. -/
def thin {φ : ℕ → ℕ} (hφ : StrictMono φ) : G →+* G where
  toFun x := x.compTendsto φ hφ.tendsto_atTop
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    obtain ⟨x,rfl⟩ := q_onto x
    obtain ⟨y,rfl⟩ := q_onto y
    rfl
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := q_onto x
    obtain ⟨y,rfl⟩ := q_onto y
    rfl

lemma thin_q {φ : ℕ → ℕ} (hφ : StrictMono φ) (x : ℕ → ℚ) :
    thin hφ (q x) = q (x ∘ φ) := rfl

lemma Light.thin {a : G} (ha : Light H a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Light (H ∘ φ) (Subsequence.thin hφ a) := by
  obtain ⟨x,rfl,hx⟩ := ha
  exact light_iff.mpr (hx.comp hφ.tendsto_atTop)

/-- After further extraction one can adjoin countably many parameters,
without changing any fixed relation already valid on the original field. -/
theorem with_parameters [Countable E] [Countable T] (ρ : E →+* G) (z : ℕ → T → ℚ) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : Type) (_ : Field F) (_ : CharZero F)
      (σ : F →+* G) (j : E →+* F) (w : T → F),
      (∀ a, σ (j a) = thin hφ (ρ a)) ∧ (∀ t, σ (w t) = q (fun n => z (φ n) t)) := by
  choose r hr using fun a => q_onto (ρ a)
  let v (n : ℕ) : E ⊕ T → ℚ := Sum.elim (fun a => r a n) (z n)
  obtain ⟨φ,hφ,hv⟩ := stable_subsequence v
  obtain ⟨F,hF,hc,σ,t,ht,_⟩ := hv.realize
  let u := t ∘ Sum.inl
  let τ := (thin hφ).comp ρ
  have e (a : E) : σ (u a) = τ a := by
    rw [RingHom.comp_apply, ← hr a]
    exact ht _
  let j : E →+* F := {
    toFun := u
    map_zero' := σ.injective (by rw [e,map_zero,map_zero])
    map_one' := σ.injective (by rw [e,map_one,map_one])
    map_add' a b := σ.injective (by rw [e,map_add,map_add,e,e])
    map_mul' a b := σ.injective (by rw [e,map_mul,map_mul,e,e]) }
  exact ⟨φ,hφ,F,hF,hc,σ,j,t ∘ Sum.inr,e,fun t => ht (.inr t)⟩

lemma drops_on_subsequence {z : ℕ → I → ℚ} (hh : Tendsto H atTop atTop)
    (hn : ¬ DegreeTest atTop H z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Drops (H ∘ φ) (z ∘ φ) := by
  obtain ⟨D,hD⟩ := not_forall.mp hn
  obtain ⟨hD,hn⟩ := not_imp.mp hD
  let r (n : ℕ) := 1 / ((n : ℝ)+1)
  have hf (n : ℕ) : ∃ᶠ m in atTop, ¬ NoRelation D (r n * H m) (z m) := by
    rw [← not_eventually]
    exact fun he => hn ⟨_,by unfold r; positivity,he⟩
  choose g hg he using fun n => frequently_atTop.mp (hf n)
  let φ : ℕ → ℕ := Nat.rec (g 0 0) fun n m => g (n+1) (m+1)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hg (n+1) (φ n+1)
  have ha (n : ℕ) : ¬NoRelation D (r n * H (φ n)) (z (φ n)) := by
    cases n with
    | zero => exact he 0 0
    | succ n => exact he (n+1) (φ n+1)
  refine ⟨φ,hφ,D,hD,fun δ hδ => ?_⟩
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const hδ,
    (hh.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 0)] with n hi hp hs
  exact ha n (hs.weaken le_rfl (mul_le_mul_of_nonneg_right hi.le hp))

variable [CharZero E] {a : I → E} {f : J → I} {c : T → E}

lemma FieldData.thin {φ : ℕ → ℕ} (h : FieldData H ρ a c f) (hφ : StrictMono φ) :
    FieldData (H ∘ φ) ((Subsequence.thin hφ).comp ρ) a c f :=
  { h with small := fun z => (h.small z).thin hφ }

variable {U : Type} [Fintype U] {y : ℕ → J → ℚ} {z : U → E} {Z : ℕ → U → ℚ}

private theorem FieldData.no_drop (h : FieldData H ρ a c f) (hh : Tendsto H atTop atTop)
    (ht : DegreeTest atTop H y) (ha : ∀ j, ρ (a (f j)) = q (fun n => y n j))
    (hz : AlgebraicIndependent (base c) z) (hZ : ∀ i, ρ (z i) = q (fun n => Z n i)) :
    ¬ Drops H Z := by
  classical
  intro hd
  have := h.fg
  have := countableField E
  obtain ⟨D,p,hp⟩ := hd.equation hh
  let b (n : ℕ) (d : ↥(shape U D)) := ((p n).coeff d.val : ℚ)
  obtain ⟨φ,hφ,F,hF,hch,σ,j,w,he,hw⟩ := with_parameters ρ b
  let := j.toAlgebra
  let := ((algebraMap E F).comp (algebraMap (base c) E)).toAlgebra
  have tower : IsScalarTower (base c) E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let L := adjoin (base c) (Set.range w)
  have hb (d) : Light (H ∘ φ) (σ (w d)) :=
    (hw d).symm ▸ (light_iff.mpr ((hp.2 d.val).comp hφ.tendsto_atTop))
  have hH := hh.comp hφ.tendsto_atTop
  have hL (v : L) : Light (H ∘ φ) (σ (algebraMap L F v)) := by
    apply light_adjoin_over hH (K := base c) (ρ := σ) _ hb v.property
    intro t
    change Light _ (σ (j t.val))
    rw [he]
    exact (h.small t).thin hφ
  have hi : AlgebraicIndependent L (algebraMap E F ∘ (a ∘ f)) := by
    refine independent hH (restrict_test hφ ht) (ρ := σ) ?_ hL
    intro i
    change σ (j (a (f i))) = _
    rw [he,ha]
    rfl
  have hi' := independent_over (L := L) (leftTower := tower) h.basis hi hz
  refine (hp.restrict hφ).dependent (ρ := σ) (x := algebraMap E F ∘ z) ?_ ?_ hi'
  · intro i
    change σ (j (z i)) = _
    rw [he,hZ]
    rfl
  · exact fun d => ⟨⟨w d,subset_adjoin _ _ (Set.mem_range_self d)⟩,hw d⟩

/-- Every finite tuple in L₀ can now be tested over k₀, even if its
representatives were chosen after the diagonal selection. A failed lower
bound on a subsequence would provide new small coefficients. -/
theorem FieldData.independent_iff (h : FieldData H ρ a c f) (hh : Tendsto H atTop atTop)
    (ht : DegreeTest atTop H y) (ha : ∀ j, ρ (a (f j)) = q (fun n => y n j))
    (hZ : ∀ i, ρ (z i) = q (fun n => Z n i)) :
    AlgebraicIndependent (base c) z ↔ DegreeTest atTop H Z := by
  refine ⟨fun hz => ?_,fun hD => independent hh hD hZ h.small⟩
  by_contra hn
  obtain ⟨φ,hφ,hd⟩ := drops_on_subsequence hh hn
  refine (h.thin hφ).no_drop (hh.comp hφ.tendsto_atTop) (restrict_test hφ ht)
    (fun j => ?_) hz (fun i => ?_) hd
  · rw [RingHom.comp_apply,ha]
    rfl
  · rw [RingHom.comp_apply,hZ]
    rfl

section Refinement
open OAI.NumberTheory.Vojta.Geometry Sequences
variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)

/-- Restrict eventual equality to any ultrafilter refining the tail filter. -/
def refineGerm : G →+* Q u where
  toFun := Quotient.lift (fun x : ℕ → ℚ => Ultrafield.mk x)
    (fun _ _ h => Ultrafield.mk_eq_mk.mpr (Filter.Eventually.filter_mono hu h))
  map_zero' := map_zero (Ultrafield.mk (u := u) (F := fun _ => ℚ))
  map_one' := map_one (Ultrafield.mk (u := u) (F := fun _ => ℚ))
  map_add' x y := by
    obtain ⟨x,rfl⟩ := q_onto x
    obtain ⟨y,rfl⟩ := q_onto y
    exact map_add (Ultrafield.mk (u := u) (F := fun _ => ℚ)) x y
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := q_onto x
    obtain ⟨y,rfl⟩ := q_onto y
    exact map_mul (Ultrafield.mk (u := u) (F := fun _ => ℚ)) x y

lemma refineGerm_q (x : ℕ → ℚ) : refineGerm hu (q x) = Ultrafield.mk x := rfl

include hu in
/-- Independence over k₀ agrees with independence in §3 for *each*
refining ultrafilter. The ordinary proof of the degree test is separate. -/
theorem FieldData.refinement (h : FieldData H ρ a c f) (hh : Tendsto H atTop atTop)
    (ht : DegreeTest atTop H y) (ha : ∀ j, ρ (a (f j)) = q (fun n => y n j))
    (hZ : ∀ i, ρ (z i) = q (fun n => Z n i)) :
    AlgebraicIndependent (base c) z ↔ AlgebraicIndependent (k (hh.mono_left hu)) (values u Z) := by
  constructor
  · intro hz
    apply independent_of_test
    intro d hd
    obtain ⟨δ,hδ,hn⟩ := (h.independent_iff hh ht ha hZ).mp hz d hd
    exact ⟨δ,hδ,hn.filter_mono hu⟩
  intro hz
  let φ := (refineGerm hu).comp ρ
  have hs (t : base c) : φ t.val ∈ k (hh.mono_left hu) := by
    obtain ⟨b,hb,ht⟩ := h.small t
    show refineGerm hu (ρ t.val) ∈ _
    rw [← hb,refineGerm_q]
    exact mk_mem_small.mpr (ht.mono_left hu)
  let g := (φ.comp (algebraMap (base c) E)).codRestrict (k (hh.mono_left hu)) hs
  refine AlgebraicIndependent.of_ringHom_of_comp_eq g φ ?_ g.injective rfl
  have e : φ ∘ z = values u Z := by
    funext i
    change refineGerm hu (ρ (z i)) = _
    rw [hZ]
    rfl
  exact e.symm ▸ hz

include hu in
/-- Enlarging to the field of §1 introduces no new small elements inside L₀. -/
theorem FieldData.constants_iff (h : FieldData H ρ a c f) (hh : Tendsto H atTop atTop)
    (ht : DegreeTest atTop H y) (ha : ∀ j, ρ (a (f j)) = q (fun n => y n j))
    (x : E) : x ∈ base c ↔ refineGerm hu (ρ x) ∈ k (hh.mono_left hu) := by
  constructor
  · intro hx
    obtain ⟨b,hb,ht⟩ := h.small ⟨x,hx⟩
    rw [← hb, refineGerm_q]
    exact mk_mem_small.mpr (ht.mono_left hu)
  intro hx
  obtain ⟨b,hb⟩ := q_onto (ρ x)
  have he := h.refinement hu hh ht ha (z := fun _ : Unit => x)
    (Z := fun n _ => b n) (fun _ => hb.symm)
  by_contra hn
  have hi := he.mp ((algebraicIndependent_singleton_iff ()).mpr (fun halg => hn (by
    have hem := mem_algebraicClosure_iff.mpr halg
    rw [h.closed] at hem
    obtain ⟨w,hw⟩ := hem
    exact hw ▸ w.property)))
  rw [← hb,refineGerm_q] at hx
  exact hi.transcendental () (isAlgebraic_algebraMap (⟨_,hx⟩ : k (hh.mono_left hu)))

end Refinement

end VojtaGVF.Subsequence
