module

public import VojtaGVF.GermIndependence
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.FunctionField
public import OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
public import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
Appendix C. Extract a sequence generic on a geometrically integral
closed subvariety and embed its function field into L₀ compatibly with
evaluation. All quantifiers here concern ordinary subsequences.
-/

@[expose] public section
noncomputable section
open Filter Topology TopologicalSpace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

namespace VojtaGVF.Subsequence

section Extraction

/-- Take a minimal closed set visited at arbitrarily large indices.
The extracted sequence eventually lies in every open meeting that set.
There is no countability assumption on the topology. -/
theorem generic_closed {X : Type*} [TopologicalSpace X] [NoetherianSpace X] (x : ℕ → X) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ n, x (σ n) ∈ Z) ∧
      ∀ U : Set X, IsOpen U → (Z ∩ U).Nonempty → ∀ᶠ n in atTop, x (σ n) ∈ U := by
  let s : Set (Closeds X) := {Z | ∃ᶠ n in atTop, x n ∈ Z}
  obtain ⟨Z, hZ, hmin⟩ := wellFounded_lt.has_min s
    ⟨⊤, Frequently.of_forall fun _ => Set.mem_univ _⟩
  obtain ⟨σ, hσ, hx⟩ := extraction_of_frequently_atTop (P := fun n => x n ∈ Z) hZ
  have hg : ∀ U : Set X, IsOpen U → ((Z : Set X) ∩ U).Nonempty →
      ∀ᶠ n in atTop, x (σ n) ∈ U := by
    rintro U ho ⟨z, hz, hu⟩
    let W : Closeds X := ⟨Uᶜ, ho.isClosed_compl⟩
    have hlt : Z ⊓ W < Z :=
      lt_of_le_not_ge inf_le_left fun h => (show z ∉ U from (h hz).2) hu
    have ha : ∀ᶠ n in atTop, x n ∉ (Z ⊓ W : Closeds X) :=
      not_frequently.mp (fun hf => hmin _ hf hlt)
    filter_upwards [hσ.tendsto_atTop.eventually ha] with n hn
    exact by_contra fun h => hn ⟨hx n, h⟩
  refine ⟨Z, Z.isClosed, ⟨⟨_, hx 0⟩, ?_⟩, σ, hσ, hx, hg⟩
  intro U V hU hV hzu hzv
  obtain ⟨n, hn⟩ := ((hg U hU hzu).and (hg V hV hzv)).exists
  exact ⟨_, hx n, hn⟩

variable {K : Type} [Field K] {X Y : Scheme.{0}}

private lemma lift_point (i : Y ⟶ X) [IsClosedImmersion i] (x : Sp K ⟶ X)
    (hx : x (Classical.arbitrary (Sp K)) ∈ Set.range i) :
    ∃ y : Sp K ⟶ Y, y ≫ i = x := by
  have : Surjective (pullback.fst x i) := by
    constructor
    intro z
    change z ∈ Set.range (pullback.fst x i)
    rw [Scheme.Pullback.range_fst, Subsingleton.elim z (Classical.arbitrary (Sp K))]
    exact hx
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst x i)
  exact ⟨inv (pullback.fst x i) ≫ pullback.snd x i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- In characteristic zero the chosen integral closed subscheme is
geometrically integral. The lift is rational and converges to its generic
point. No finite type assumption is needed beyond Noetherianity here. -/
theorem rational_subsequence [CharZero K] [NoetherianSpace X] (π : X ⟶ Sp K)
    (x : ℕ → (Sp K ⟶ X)) (hx : ∀ n, x n ≫ π = 𝟙 _) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (i : Y ⟶ X), IsClosedImmersion i ∧
      GeometricallyIntegral (i ≫ π) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ y : ℕ → (Sp K ⟶ Y), (∀ n, y n ≫ i = x (σ n)) ∧
        (∀ n, y n ≫ i ≫ π = 𝟙 _) ∧
        ∀ z : Sp K, Tendsto (fun n => y n z) atTop (𝓝 (genericPoint Y)) := by
  let z := Classical.arbitrary (Sp K)
  obtain ⟨Z, hZ, hirr, σ, hσ, hm, hg⟩ := generic_closed (fun n => x n z)
  obtain ⟨Y, i, hY, hi, hr⟩ := exists_closed_subvar hZ hirr
  subst Z
  choose y hy using fun n => lift_point i (x (σ n)) (hm n)
  have hp (n : ℕ) : y n ≫ i ≫ π = 𝟙 _ := by rw [← Category.assoc, hy, hx]
  have hf (U : Set Y) (ho : IsOpen U) (hu : U.Nonempty) :
      ∀ᶠ n in atTop, y n z ∈ U := by
    obtain ⟨V, hv, rfl⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp ho
    obtain ⟨u, h⟩ := hu
    filter_upwards [hg V hv ⟨i u, ⟨u, rfl⟩, h⟩] with n hn
    change (y n ≫ i) z ∈ V
    rw [hy]
    exact hn
  refine ⟨Y, hY, i, hi, geom_integral_of_dense _ ?_, σ, hσ, y, hy, hp, ?_⟩
  · refine dense_iff_inter_open.mpr fun U ho hu => ?_
    obtain ⟨n, hn⟩ := (hf U ho hu).exists
    exact ⟨_, hn, y n, hp n, z, rfl⟩
  · intro w
    rw [Subsingleton.elim w z]
    exact tendsto_nhds.mpr fun U ho hu => hf U ho ⟨_, hu⟩

/-- For a bounded degree sequence, take one fixed degree and converge
on countably many normalized costs or heights. The bounds and the start of
the bounded tail may depend on the model. -/
theorem diagonal {I : Type*} [Countable I] {D : ℕ} (d : ℕ → ℕ) (hd : ∀ n, d n ≤ D)
    (f : I → ℕ → ℝ) (hf : ∀ i, ∃ B, ∀ᶠ n in atTop, |f i n| ≤ B) :
    ∃ (σ : ℕ → ℕ) (e : ℕ) (a : I → ℝ), StrictMono σ ∧ (∀ n, d (σ n) = e) ∧
      ∀ i, Tendsto (f i ∘ σ) atTop (𝓝 (a i)) := by
  classical
  obtain ⟨e, he⟩ := (frequently_exists (p := fun e : Fin (D+1) => fun n => d n = e.val)).mp
    (Frequently.of_forall (f := atTop) fun n => ⟨⟨d n, Nat.lt_succ_of_le (hd n)⟩, rfl⟩)
  obtain ⟨φ, hφ, hde⟩ := extraction_of_frequently_atTop he
  choose B hb using hf
  have hn (i) : 0 ≤ B i := by
    obtain ⟨n,h⟩ := (hb i).exists
    exact (abs_nonneg _).trans h
  let b (n : ℕ) (i : I) : Metric.closedBall (0 : ℝ) (B i) :=
    if h : |f i n| ≤ B i then ⟨f i n, by simpa [Metric.mem_closedBall, Real.dist_eq] using h⟩
    else ⟨0, Metric.mem_closedBall_self (hn i)⟩
  obtain ⟨v, ψ, hψ, ht⟩ := CompactSpace.tendsto_subseq (b ∘ φ)
  refine ⟨φ ∘ ψ, e.val, fun i => v i, hφ.comp hψ, fun n => hde _, fun i => ?_⟩
  apply (tendsto_subtype_rng.mp (tendsto_pi_nhds.mp ht i)).congr'
  filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (hb i)] with n h
  change (b ((φ ∘ ψ) n) i).val = _
  simp only [b, h, ↓reduceDIte]
  rfl

end Extraction

/-- Lift a map of fields through a common target ring, checking its range
only on generators. In the inverse step we only cancel genuine units. -/
private lemma lift_generators {K E I : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    (v : K →+* G) (ρ : E →+* G) (b : I → K) (a : I → E)
    (hg : IntermediateField.adjoin ℚ (Set.range b) = ⊤)
    (ha : ∀ i, ρ (a i) = v (b i)) :
    ∃ e : K →ₐ[ℚ] E, (∀ i, e (b i) = a i) ∧ ∀ t, ρ (e t) = v t := by
  have incl (z : K) : ∃ x : E, ρ x = v z := by
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range b) := by rw [hg]; trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem z h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨_, ha i⟩
    | algebraMap c =>
      exact ⟨algebraMap ℚ E c, DFunLike.congr_fun
        (Subsingleton.elim (ρ.comp (algebraMap ℚ E)) (v.comp (algebraMap ℚ K))) c⟩
    | add x y _ _ hx hy =>
      obtain ⟨X,hX⟩ := hx
      obtain ⟨Y,hY⟩ := hy
      exact ⟨X + Y, by rw [map_add, hX, hY, map_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨X,hX⟩ := hx
      obtain ⟨Y,hY⟩ := hy
      exact ⟨X * Y, by rw [map_mul, hX, hY, map_mul]⟩
    | inv x _ hx =>
      obtain ⟨X,hX⟩ := hx
      obtain ⟨w, hw⟩ := q_onto (v x)
      exact ⟨X⁻¹, (inv_rep (hX.trans hw.symm)).trans (inv_rep hw.symm).symm⟩
  choose f hf using incl
  let e : K →+* E :=
    { toFun := f
      map_one' := ρ.injective (by rw [hf, map_one, map_one])
      map_zero' := ρ.injective (by rw [hf, map_zero, map_zero])
      map_add' x y := ρ.injective (by rw [hf, map_add, map_add, hf, hf])
      map_mul' x y := ρ.injective (by rw [hf, map_mul, map_mul, hf, hf]) }
  exact ⟨e.toRatAlgHom, fun i => ρ.injective ((hf _).trans (ha i).symm), hf⟩

variable {X : Scheme.{0}} [IsIntegral X] {x : ℕ → X.pt ℚ}
    (hx : Tendsto (fun n => (x n).support) atTop (𝓝 (genericPoint X)))

/-- A rational function is evaluated along a generic sequence, modulo eventual equality. -/
def ordinaryMap : X.Fn →+* G where
  toFun t := q (eval x t)
  map_one' := ((eq (y := 1)).mpr (eval_one hx)).trans (map_one _)
  map_zero' := zero.mpr (eval_zero hx)
  map_add' t s := ((eq (y := eval x t + eval x s)).mpr (eval_add hx t s)).trans (map_add ..)
  map_mul' t s := ((eq (y := eval x t * eval x s)).mpr (eval_mul hx t s)).trans (map_mul ..)

include hx in
/-- The field L₀ produced in Appendix C contains the original function
field. Every rational function has the prescribed specialization, including
functions not on the list of generators. The small field k₀ cuts out
exactly those whose normalized heights go to zero on this subsequence.
The same subsequence suffices for the independence test of all finite
tuples, without knowing them in advance. -/
theorem function_field [CharZero X.Fn] {I : Type} [Fintype I] (b : I → X.Fn)
    (hb : IntermediateField.adjoin ℚ (Set.range b) = ⊤)
    {H : ℕ → ℝ} (hh : Tendsto H atTop atTop) :
    ∃ (φ : ℕ → ℕ) (E : Type) (_ : Field E) (_ : CharZero E)
      (ρ : E →+* G) (e : X.Fn →ₐ[ℚ] E) (J T : Type) (_ : Fintype J) (_ : Fintype T)
      (f : J → I) (c : T → E), StrictMono φ ∧ Function.Injective f ∧
      (∀ t, ρ (e t) = q (eval x t ∘ φ)) ∧
      Relations.DegreeTest atTop (H ∘ φ) (fun n j => eval x (b (f j)) (φ n)) ∧
      FieldData (H ∘ φ) ρ (e ∘ b) c f ∧
      (∀ t, e t ∈ base c ↔ Tendsto (fun n => height (eval x t (φ n)) / H (φ n)) atTop (𝓝 0)) ∧
      ∀ {U : Type} [Fintype U] (v : U → X.Fn), AlgebraicIndependent (base c) (e ∘ v) ↔
        Relations.DegreeTest atTop (H ∘ φ) (fun n j => eval x (v j) (φ n)) := by
  let y (n : ℕ) (i : I) := eval x (b i) n
  obtain ⟨φ,E,hE,hchar,ρ,a,J,T,hJ,hT,f,c,hφ,hf,ha,ht,hs⟩ := extract_field y hh
  have hx' : Tendsto (fun n => (x (φ n)).support) atTop (𝓝 (genericPoint X)) :=
    hx.comp hφ.tendsto_atTop
  obtain ⟨e, he, hv⟩ := lift_generators (ordinaryMap hx') ρ b a hb ha
  have heq : e ∘ b = a := funext he
  refine ⟨φ,E,hE,hchar,ρ,e,J,T,hJ,hT,f,c,hφ,hf,hv,ht,heq.symm ▸ hs,fun t => ?_,?_⟩
  · rw [hs.small_iff (hh.comp hφ.tendsto_atTop) ht ha, hv]
    exact light_iff
  · intro U _ v
    exact hs.independent_iff (hh.comp hφ.tendsto_atTop) ht (fun j => ha (f j)) (fun i => hv (v i))

end VojtaGVF.Subsequence
