module
public import VojtaGVF.ResidueBound
public import VojtaGVF.Coherent
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import all OAI.NumberTheory.Transcendence.Geo.SmoothCharts

@[expose] public section
noncomputable section
open Filter Topology Module Function CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Coherent
open LogFibre ModSh
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {M : ModSh.{0,0,0} X.𝒪}
local notation "η" => genericPoint X

omit [IsLocallyNoetherian X] in
/-- A sheaf of finite type with a nonzero generic fibre has a nonzero
generization map from every stalk. -/
private lemma exists_generic (h : M.FT) (x : X) (hne : ∃ v : M (genericPoint X), v ≠ 0) :
    ∃ v : M x, toGeneric M x v ≠ 0 := by
  obtain ⟨ι,_,p⟩ := h x
  obtain ⟨g,hg,hs⟩ := genAt_iff.mp p
  obtain ⟨v,hv⟩ := hne
  obtain ⟨w,rfl⟩ := at_generic hs v
  by_contra! hn
  have hz : g η = 0 := by
    refine Finsupp.basisSingleOne.ext (fun i => ?_)
    exact (toGeneric_apply (hg.column i)).symm.trans (hn _)
  exact hv (by rw [hz,LinearMap.zero_apply])

abbrev dual (h : M.FP) := h.ihom X.𝒪.self
abbrev bidual (h : M.FP) := dual (dual_fp h)

omit [IsLocallyNoetherian X] in
lemma dual_toGeneric (h : M.FP) (x : X) (f : dual h x) (v : M x) :
    toGeneric (dual h) x f (toGeneric M x v) = X.toFn x (f v) := by
  obtain ⟨a,ha,rfl⟩ := (dual h).exists_regAt f
  obtain ⟨b,hb,rfl⟩ := M.exists_regAt v
  rw [toGeneric_apply ha,toGeneric_apply hb]
  exact (X.regAt_𝒪.mp (h.regAt_ihom_iff.mp ha b hb)).toFn.symm

lemma eval_toGeneric (h : M.FP) (x : X) (v : M x) :
    toGeneric (bidual h) x (Dual.eval (X.Os x) _ v) =
      Dual.eval X.Fn _ (toGeneric M x v) := by
  obtain ⟨b,hb,rfl⟩ := M.exists_regAt v
  have he : (bidual h).RegAt x (fun y => Dual.eval (X.Os y) _ (b y)) := by
    rw [(dual_fp h).regAt_ihom_iff]
    exact fun f hf => h.regAt_ihom_iff.mp hf b hb
  rw [toGeneric_apply hb]
  exact toGeneric_apply he

private lemma minors {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] K) (a b : Dual K V) (u v : V) :
    a u * b v = b u * a v := by
  have he (t : V) : t = e t • e.symm 1 := by
    apply e.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [he u,he v, map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ac_rfl

/-- Over a smooth base the dual of a coherent sheaf of generic rank one
is a line bundle, including above the non-free locus of the original sheaf. -/
theorem dual_rank_one {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] (h : M.FP)
    (e : M (genericPoint X) ≃ₗ[X.Fn] X.Fn) : (dual h).VBOfRank 1 := by
  intro x
  have := π.isRegularLocalRing x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  have := π.isDomain_os x
  have hn : ∃ f : dual h η, f ≠ 0 :=
    ⟨e.toLinearMap, fun h => (show (1 : X.Fn) ≠ 0 from one_ne_zero) <| (e.apply_symm_apply 1).symm.trans
      (DFunLike.congr_fun h (e.symm 1))⟩
  obtain ⟨f,hf⟩ := exists_generic (dual_fp h).ft x hn
  have hs : ∃ (g : Dual (X.Os x) (M x)) (v : M x), g v ≠ 0 := by
    refine ⟨f,?_⟩
    by_contra! he
    exact hf ((congrArg (toGeneric (dual h) x) (LinearMap.ext he)).trans (map_zero _))
  have hz (g l : Dual (X.Os x) (M x)) (a b : M x) : g a * l b = l a * g b := by
    apply X.toFn_injective x
    simp only [map_mul, ← dual_toGeneric h]
    exact minors e _ _ _ _
  exact (dual_fp h x).freeAt (dual_free hs hz).some

theorem is_line {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] (h : M.FP)
    (e : M (genericPoint X) ≃ₗ[X.Fn] X.Fn) :
    ∃ T : X.Line, Nonempty (T.toMod.Equiv (bidual h)) := by
  classical
  suffices h' : (bidual h).VBOfRank 1 from
    exists_lineBundle_iff.mpr fun x => (h' x).reindex (Fintype.equivOfCardEq (by simp))
  intro x
  obtain ⟨b⟩ := (dual_rank_one π h e x).exists_basis
  exact (dual_fp (dual_fp h) x).freeAt b.dualBasis

omit [IsLocallyNoetherian X] in
lemma wedge_toGeneric (M : ModSh.{0,0,0} X.𝒪) (x : X) (r : ℕ) :
    toGeneric (M.exterior r) x = Wedge.mapₛₗ r (toGeneric M x) := by
  apply Wedge.ext (P := Wedge X.Fn r (M η))
  intro v
  choose s hs he using fun i => M.exists_regAt (v i)
  rw [← funext he]
  exact (toGeneric_apply (M.regAt_wedge hs)).trans
    ((congrArg (Wedge.wedge X.Fn r) (funext fun i => (toGeneric_apply (hs i)).symm)).trans
      (Wedge.mapₛₗ_wedge (toGeneric M x) _).symm)

private lemma normalize {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin (n+1)) K V) (w : Wedge K (n+1) V) (hw : w ≠ 0) :
    ∃ u : Basis (Fin (n+1)) K V, Wedge.wedge K (n+1) u = w := by
  let a := Wedge.volume b w
  have ha : a ≠ 0 := fun he => hw ((Wedge.volume b).injective (he.trans (map_zero _).symm))
  let t (i : Fin (n+1)) := if i = 0 then Units.mk0 a ha else 1
  refine ⟨b.unitsSMul t,?_⟩
  have he : ⇑(b.unitsSMul t) = fun i => (t i : K) • b i :=
    funext fun i => Basis.unitsSMul_apply _
  rw [he, AlternatingMap.map_smul_univ]
  have ht : (∏ i, (t i : K)) = a := by simp [t, apply_ite Units.val]
  rw [ht]
  exact Wedge.volume_smul b w

local instance bidualModule (h : M.FP) : Module X.Fn (bidual h (genericPoint X)) :=
  genericModule _

local instance stalkModule (h : M.FP) (x : X) : Module (X.Os x) (bidual h x) :=
  (bidual h).instModule _

/-- Identify the bidual on the generic point by evaluation. -/
def evalGeneric (h : M.FP) (e : M (genericPoint X) ≃ₗ[X.Fn] X.Fn) :
    M (genericPoint X) ≃ₗ[X.Fn] bidual h (genericPoint X) := by
  let : Module.Finite X.Fn (M η) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact Module.evalEquiv X.Fn (M η)

lemma evalGeneric_apply (h : M.FP) (e : M (genericPoint X) ≃ₗ[X.Fn] X.Fn)
    (v : M (genericPoint X)) : evalGeneric h e v = Dual.eval X.Fn _ v := rfl

lemma generator (h : M.FP) (e : M (genericPoint X) ≃ₗ[X.Fn] X.Fn)
    {T : X.Line} (t : T.toMod.Equiv (bidual h)) (x : X) :
    ∃ (a : X.Os x) (v : M x), X.toFn x a ≠ 0 ∧ a • t x (1 : X.Os x) = Dual.eval (X.Os x) _ v ∧
      X.toFn x a • (T.coeff x)⁻¹ • (evalGeneric h e).symm (t η (1 : X.Fn)) =
        toGeneric M x v := by
  obtain ⟨v,hv⟩ := exists_generic h.ft x ⟨e.symm 1,fun hz =>
    (show (1 : X.Fn) ≠ 0 from one_ne_zero) ((e.apply_symm_apply 1).symm.trans ((congrArg e hz).trans (map_zero _)))⟩
  let a : X.Os x := (t x).symm (Dual.eval (X.Os x) _ v)
  have ha : a • t x (1 : X.Os x) = Dual.eval (X.Os x) _ v := by
    rw [← map_smul]
    change t x (a * 1 : X.Os x) = _
    rw [mul_one]
    exact (t x).apply_symm_apply _
  have he : X.toFn x a • (T.coeff x)⁻¹ • (evalGeneric h e).symm (t η (1 : X.Fn)) =
      toGeneric M x v := by
    apply (evalGeneric h e).injective
    rw [map_smul,map_smul,LinearEquiv.apply_symm_apply,evalGeneric_apply,← eval_toGeneric h,← ha,
      LinearMap.map_smulₛₗ]
    have ht := naturality t.toHom x (1 : X.Os x)
    rw [line_frame] at ht
    let l : X.Fn →ₗ[X.Fn] bidual h η := fibreMap t.toHom
    have hs := (map_smul l (T.coeff x)⁻¹ 1).symm
    rw [smul_eq_mul,mul_one] at hs
    exact congrArg (X.toFn x a • ·) (hs.trans ht)
  exact ⟨a,v,fun hz => hv (by rw [← he,hz,zero_smul]),ha,he⟩

variable {n : ℕ}

/-- The determinant of a coherent module is the actual double dual
of its top exterior power. This specification includes the isomorphism
as a sheaf and not just pointwise relations on stalks. -/
def IsDet (M : ModSh.{0,0,0} X.𝒪) (T : X.Line) : Prop :=
  ∃ (h : (M.exterior (finrank X.Fn (M (genericPoint X)))).FP) (hd : (dual h).FP),
    Nonempty (T.toMod.Equiv (dual hd))

omit [IsLocallyNoetherian X] in
lemma rank_basis (h : M.FP) (hr : 0 < finrank X.Fn (M (genericPoint X))) :
    ∃ m : ℕ, Nonempty (Basis (Fin (m+1)) X.Fn (M (genericPoint X))) := by
  have : Module.Finite X.Fn (M η) := (h.ft η).finite
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact ⟨m,⟨Module.finBasisOfFinrankEq X.Fn _ hm⟩⟩

theorem det_exists {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] (h : M.FP)
    (hr : 0 < finrank X.Fn (M (genericPoint X))) : ∃ T : X.Line, IsDet M T := by
  obtain ⟨m,⟨b⟩⟩ := rank_basis h hr
  unfold IsDet
  rw [finrank_eq_card_basis b,Fintype.card_fin]
  obtain ⟨T,ht⟩ := is_line π (exterior_fp h m) (Wedge.volume b)
  exact ⟨T,exterior_fp h m,dual_fp _,ht⟩

open Cotangent

theorem IsDet.inclusion {T : X.Line} (ht : IsDet M T)
    (b : Basis (Fin (n+1)) X.Fn (M (genericPoint X))) :
    ∃ v : Basis (Fin (n+1)) X.Fn (M (genericPoint X)), DetInclusion (M := M) T v := by
  unfold IsDet at ht
  rw [finrank_eq_card_basis b,Fintype.card_fin] at ht
  obtain ⟨h,_,⟨t⟩⟩ := ht
  let e := evalGeneric h (Wedge.volume b)
  let w := e.symm (t η (1 : X.Fn))
  have hw : w ≠ 0 := by
    intro hw'
    have he := e.symm.injective (hw'.trans (map_zero _).symm)
    exact (show (1 : X.Fn) ≠ 0 from one_ne_zero) ((t η).injective (he.trans (map_zero _).symm))
  obtain ⟨v,hv⟩ := normalize b w hw
  refine ⟨v,fun y => ?_⟩
  obtain ⟨a,u,ha,hu,he⟩ := generator h (Wedge.volume b) t y
  refine ⟨t y (1 : X.Os y),a,u,ha,hu,?_⟩
  rw [hv,← wedge_toGeneric]
  exact he

end VojtaGVF.Coherent

namespace VojtaGVF.Cotangent
open Coherent LogFibre logCotangent
open AlgebraicGeometry.Scheme.IdealSheafData
open Geo.SmoothID

variable {X : Scheme.{0}} {π : X ⟶ Sp ℚ} {B : Set X} {M : ModSh.{0,0,0} X.𝒪}
  (φ : M.Hom (logCotangent π B))

/-- A nonzero residue at the generic point of a branch, read in a
chart around any point y of that branch. A nonzero class modulo P
remains nonzero in the fraction field of the branch. -/
def HasResidue (y : X) (P : Ideal (X.Os y)) : Prop :=
  ∃ (n : ℕ) (m : Fin n → MonoidAt B y),
    IsLogChart π B y (α B y ∘ m) ∧
    ∃ b : Basis (Fin n) (X.Os y) (logCotangent π B y),
      (∀ i, b i = logCotangent.dlog π B y (m i)) ∧
      ∃ i, α B y (m i) ∈ P ∧ ∃ x : M y, Ideal.Quotient.mk P (b.coord i (φ y x)) ≠ 0

def branches : Set X :=
  {z | ∃ (y : X) (P : Sp (X.Os y)), P.asIdeal ∈ ((boundaryIdeal B).stalk y).minimalPrimes ∧
    HasResidue φ y P.asIdeal ∧ X.fromSpecStalk y P = z}

theorem branches_maximal {z : X} (hc : IsClosed B) (hz : z ∈ branches φ) :
    Maximal (· ∈ B) z := by
  obtain ⟨y,P,hP,_,rfl⟩ := hz
  refine ⟨(mem_support_boundaryIdeal hc).mp ((mem_from _ _ _).mpr hP.1.2),?_⟩
  intro w hw hp
  have hle : y ≤ X.fromSpecStalk y P := X.range_fromSpecStalk.le (Set.mem_range_self P)
  obtain ⟨Q,rfl⟩ := X.range_fromSpecStalk.ge (hle.trans hp)
  change PrimeSpectrum (X.Os y) at Q
  have hq := (mem_from (boundaryIdeal B) y Q).mp ((mem_support_boundaryIdeal hc).mpr hw)
  have hp' : Q.asIdeal ≤ P.asIdeal := (specOrderIsoPrimeSpectrum _).le_iff_le.mpr
    ((X.fromSpecStalk y).le_iff_of_isPreimmersion.mp hp)
  have he : P.asIdeal ≤ Q.asIdeal := hP.2 ⟨Q.isPrime,hq⟩ hp'
  exact (X.fromSpecStalk y).le_iff_of_isPreimmersion.mpr
    ((specOrderIsoPrimeSpectrum _).le_iff_le.mp he)

theorem branches_finite [AlgebraicGeometry.IsNoetherian X] (hc : IsClosed B) :
    (branches φ).Finite :=
  (finite_peaks ⟨B,hc⟩).subset fun _ hz => branches_maximal φ hc hz

/-- The union of precisely the components detected by the generic
residue test. The union can be taken over the ground field. -/
def residueSupport : Set X := ⋃ z ∈ branches φ, closure {z}

theorem residueSupport_subset (hc : IsClosed B) : residueSupport φ ⊆ B :=
  Set.iUnion₂_subset fun _ hz => closure_minimal
    (Set.singleton_subset_iff.mpr (branches_maximal φ hc hz).1) hc

theorem residueSupport_closed [AlgebraicGeometry.IsNoetherian X] (hc : IsClosed B) :
    IsClosed (residueSupport φ) :=
  (branches_finite φ hc).isClosed_biUnion fun _ _ => isClosed_closure

theorem supported : ResiduesSupportedOn (residueSupport φ) φ := by
  intro y hy n m hm b hb P hP i hi x
  by_contra ht
  let Q : Sp (X.Os y) := ⟨P,hP.1.1⟩
  have hz : X.fromSpecStalk y Q ∈ branches φ :=
    ⟨y,Q,hP,⟨n,m,hm,b,hb,i,hi,x,ht⟩,rfl⟩
  exact hy (Set.mem_iUnion₂.mpr
    ⟨_,hz,specializes_iff_mem_closure.mp (X.range_fromSpecStalk.le (Set.mem_range_self Q))⟩)

open IsLocalRing

private lemma prime_of_germ {y : X} (P : Sp (X.Os y)) {s : X.Raw} (hs : X.RegAt y s) :
    s y ∈ P.asIdeal ↔ s (X.fromSpecStalk y P) ∈ maximalIdeal _ := by
  let z := X.fromSpecStalk y P
  have hz : z ⤳ y := X.range_fromSpecStalk.le (Set.mem_range_self P)
  have he : PrimeSpectrum.comap (X.generizationOs hz) (closedPoint (X.Os z)) = P := by
    apply (X.fromSpecStalk y).isEmbedding.injective
    exact (congrArg Scheme.pt.support (X.ptOs_map_generizationOs hz)).trans (Scheme.pt.support_ptOs z)
  rw [← hs.generizationOs hz]
  exact (congrArg (fun Q : Sp (X.Os y) => s y ∈ Q.asIdeal) he).symm.to_iff

private lemma at_branch {y z : X} (hz : z ⤳ y) {p : X → Prop} (h : ∀ᶠ t in 𝓝 y, p t) : p z :=
  (h.filter_mono hz).self_of_nhds

private lemma closed_minimal {z : X} (hc : IsClosed B) (h : Maximal (· ∈ B) z) :
    maximalIdeal (X.Os z) ∈ ((boundaryIdeal B).stalk z).minimalPrimes := by
  let P : Sp (X.Os z) := closedPoint (X.Os z)
  have hp : X.fromSpecStalk z P = z := Scheme.fromSpecStalk_closedPoint
  have hm : (boundaryIdeal B).stalk z ≤ P.asIdeal := by
    rw [← mem_from, hp, mem_support_boundaryIdeal hc]
    exact h.1
  refine ⟨⟨P.isPrime,hm⟩,?_⟩
  rintro Q ⟨hq,hQ⟩ hl
  let q : Sp (X.Os z) := ⟨Q,hq⟩
  have hz : X.fromSpecStalk z q ∈ B :=
    (mem_support_boundaryIdeal hc).mp ((mem_from _ _ q).mpr hQ)
  have hle := h.2 hz (X.range_fromSpecStalk.le (Set.mem_range_self q))
  have hle' : X.fromSpecStalk z q ≤ X.fromSpecStalk z P := hp.symm ▸ hle
  exact (specOrderIsoPrimeSpectrum _).le_iff_le.mpr
    ((X.fromSpecStalk z).le_iff_of_isPreimmersion.mp hle')

/-- The test by local branches gives exactly the generic residue
test, with coefficients reduced in the residue field of the generic point. -/
theorem branches_iff (snc : SNC π B) {z : X} :
    z ∈ branches φ ↔ Maximal (· ∈ B) z ∧ HasResidue φ z (maximalIdeal (X.Os z)) := by
  refine ⟨fun hz => ⟨branches_maximal φ snc.isClosed hz,?_⟩,
    fun ⟨hm,hr⟩ => ⟨z,closedPoint _,closed_minimal snc.isClosed hm,hr,
      Scheme.fromSpecStalk_closedPoint⟩⟩
  obtain ⟨y,P,_,⟨n,m,hm,b,hb,i,hi,x,hx⟩,rfl⟩ := hz
  let z := X.fromSpecStalk y P
  have hz : z ⤳ y := X.range_fromSpecStalk.le (Set.mem_range_self P)
  choose t ht he using fun j => (boundaryLog B).exists_regAt (m j)
  have hr (j) := X.regAt_𝒪.mp (PrelogSh.raw_regAt (ht j))
  have chart : IsLogChart π B y (fun j => α B y (t j y)) := by
    simp_rw [he]
    exact hm
  have hz' := at_branch hz (chart.eventually (fun j w => α B w (t j w)) hr snc.nc.isCartier)
  obtain ⟨c,hc⟩ := exists_basis snc.nc (fun j => t j z) hz'
  refine ⟨n,_,hz',c,hc,i,(prime_of_germ P (hr i)).mp (by change α B y (t i y) ∈ _; rwa [he]),?_⟩
  obtain ⟨s,hs,rfl⟩ := M.exists_regAt x
  choose a ha ha' using fun j => X.exists_regAt (b.coord j (φ y (s y)))
  let N := logCotangent π B
  let d : Fin n → N.Raw := fun j w => logCotangent.dlog π B w (t j w)
  have hd : N.RegAt y (∑ j, a j • d j) :=
    N.regAt_sum fun j _ => (ha j).smul (M := N) (regAt_dlog π B (ht j))
  have eq : φ.rawMap s y = (∑ j, a j • d j) y := by
    rw [Finset.sum_apply]
    change φ y (s y) = ∑ j, a j y • logCotangent.dlog π B y (t j y)
    simp_rw [ha',he,← hb]
    exact (b.sum_repr (φ y (s y))).symm
  have heq := at_branch hz (Sheets.RegAt.eventuallyEq (φ.regAt hs) hd eq)
  rw [Finset.sum_apply] at heq
  change φ z (s z) = ∑ j, a j z • logCotangent.dlog π B z (t j z) at heq
  simp_rw [← hc] at heq
  refine ⟨s z,?_⟩
  rw [Ne,Ideal.Quotient.eq_zero_iff_mem,heq]
  have hne : a i z ∉ maximalIdeal (X.Os z) := by
    rw [← prime_of_germ P (ha i),ha']
    exact fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  simpa [map_sum, Basis.coord_apply, Finsupp.single_apply, mul_ite] using hne

/-- A closed set is a finite union indexed precisely by its
component generic points. -/
lemma components {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y] {Z : Set Y} (h : IsClosed Z) :
    ∃ s : Finset Y, (∀ y, y ∈ s ↔ Maximal (· ∈ Z) y) ∧
      Z = ⋃ y ∈ s, closure {y} := by
  classical
  let W : TopologicalSpace.Closeds Y := ⟨Z,h⟩
  refine ⟨(finite_peaks W).toFinset,fun y => Set.Finite.mem_toFinset _,Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨z,hz,hm⟩ := exists_maximal_ge (Z := W) hy
    exact Set.mem_iUnion₂.mpr ⟨z,(Set.Finite.mem_toFinset _).mpr hm,specializes_iff_mem_closure.mp hz⟩
  · refine Set.iUnion₂_subset fun y hy => closure_minimal (Set.singleton_subset_iff.mpr ?_) h
    exact ((Set.Finite.mem_toFinset _).mp hy).1

private lemma ordinary_dx (π : X ⟶ Sp ℚ) (B : Set X) (z : X) (t : X.Os z) :
    (logCotangent.inclusion π B).homId z (cotangent.dx π z t) = dx π B z t :=
  inclusion_dx π B z t

/-- At a component generic point the test is independent of coordinates:
its kernel is precisely the image of regular differentials. -/
theorem branches_iff_pole (snc : SNC π B) {z : X} :
    z ∈ branches φ ↔ Maximal (· ∈ B) z ∧
      ∃ v, φ z v ∉ Set.range ((logCotangent.inclusion π B).homId z) := by
  classical
  rw [branches_iff φ snc]
  refine and_congr_right fun h => ⟨?_,?_⟩
  · rintro ⟨n,m,hc,b,hb,i,hi,v,hv⟩
    refine ⟨v,?_⟩
    rintro ⟨w,hw⟩
    let a := cotangent.basis hc.chart
    apply hv
    rw [← hw,← a.sum_repr w,map_sum,map_sum,Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.sum_mem _ fun j _ => ?_
    simp only [map_smul, a, cotangent.basis_apply,
      ordinary_dx, comp_apply, dx_α, ← hb, map_smul]
    by_cases e : j = i
    · subst j
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hi)
    · simp [Basis.coord_apply, e]
  · rintro ⟨v,hv⟩
    obtain ⟨t,ht⟩ := snc.exists_logChart z rfl
    obtain ⟨m,_,rfl⟩ := exists_log_raw snc.nc ht
    obtain ⟨b,hb⟩ := exists_basis snc.nc (fun i => m i z) ht
    refine ⟨_,_,ht,b,hb,?_⟩
    by_contra hzero
    have hd (i) : α B z (m i z) ∣ b.coord i (φ z v) := by
      suffices (∏ j ∈ ({i} : Finset _), α B z (m j z)) ∣ b.coord i (φ z v) by simpa
      apply remove_factors ht
      rintro P hP j hj hij
      obtain rfl := Finset.mem_singleton.mp hj
      have hl := le_maximalIdeal hP.1.1.ne_top
      have he := (closed_minimal snc.isClosed h).2 hP.1 hl
      exact he (Ideal.Quotient.eq_zero_iff_mem.mp (of_not_not fun e => hzero ⟨_,hl hij,v,e⟩))
    choose r hr using hd
    apply hv
    refine ⟨∑ i, r i • cotangent.dx π z (α B z (m i z)),?_⟩
    rw [map_sum,← b.sum_repr (φ z v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = b.coord i (φ z v) • b i
    rw [map_smul, ordinary_dx, dx_α, hr, hb,
      mul_smul, smul_comm]

private lemma maximal_down {Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] {y : Y} {D : Set X}
    (hm : Maximal (· ∈ f ⁻¹' D) y) : Maximal (· ∈ D) (f y) := by
  refine ⟨hm.1,fun z hz h => ?_⟩
  obtain ⟨w,hw,rfl⟩ := Flat.generalizingMap f (show z ⤳ f y from h)
  exact (show y ⤳ w from hm.2 hz hw).map f.continuous

/-- Components after a flat base change can be tested by reducing the
coefficients at their own generic points. -/
theorem baseChange_iff (snc : SNC π B) {Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] {y : Y} :
    Maximal (· ∈ f ⁻¹' residueSupport φ) y ↔
    Maximal (· ∈ f ⁻¹' B) y ∧
      HasResidue φ (f y) ((maximalIdeal (Y.Os y)).comap (f.mapOs y)) := by
  rw [maximalIdeal_comap]
  have sub (z : X) (hz : z ∈ branches φ) : z ∈ residueSupport φ :=
    Set.mem_iUnion₂.mpr ⟨z,hz,subset_closure rfl⟩
  constructor
  · intro h
    have hm := maximal_down f h
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp hm.1
    have hl : f y ≤ z := specializes_iff_mem_closure.mpr hz'
    have hb := (branches_iff φ snc).mp (show f y ∈ branches φ by
      rw [(Specializes.antisymm (hm.2 (sub _ hz) hl) hl).eq]
      exact hz)
    refine ⟨⟨hb.1.1,fun w hw hle => h.2 ?_ hle⟩,hb.2⟩
    have hfw : f y ≤ f w := (show w ⤳ y from hle).map f.continuous
    change f w ∈ residueSupport φ
    rw [← (Specializes.antisymm (hb.1.2 hw hfw) hfw).eq]
    exact h.1
  · rintro ⟨hm,h⟩
    exact ⟨sub _ ((branches_iff φ snc).mpr ⟨maximal_down f hm,h⟩),
      fun _ hz => hm.2 (residueSupport_subset φ snc.isClosed hz)⟩

variable [IsIntegral X]

private lemma vb_injective (h : M.VB) (x : X) :
    Injective (toGeneric M x) := by
  classical
  obtain ⟨ι,hι,hx⟩ := h x
  let := Fintype.ofFinite ι
  obtain ⟨s,hs,hb⟩ := ModSh.freeAt_iff_basis.mp hx
  obtain ⟨b,he⟩ := hb.self_of_nhds
  obtain ⟨c,hc⟩ := at_generic hb
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hv : ∑ i, (X.toFn x (b.repr u i)) • c i = 0 := by
    have e (i) : toGeneric M x (b i) = c i := by
      rw [he,hc,toGeneric_apply (hs i)]
    have h' := congrArg (toGeneric M x) (b.sum_repr u)
    rw [map_sum] at h'
    simpa only [LinearMap.map_smulₛₗ, e,hu] using h'
  have h0 := Fintype.linearIndependent_iff.mp c.linearIndependent _ hv
  have h1 (i) : b.repr u i = 0 := X.toFn_injective x ((h0 i).trans (map_zero _).symm)
  exact (b.sum_repr u).symm.trans (by simp [h1])

private lemma positive_rank {N : ModSh.{0,0,0} X.𝒪} (hv : N.VB) (G : N.Sub) (hn : G ≠ ⊥)
    (h : G.mod.FP) : 0 < finrank X.Fn (G.mod (genericPoint X)) := by
  have : Module.Finite X.Fn (G.mod (genericPoint X)) := (h.ft _).finite
  refine finrank_pos_iff.mpr (not_subsingleton_iff_nontrivial.mp fun ht => hn ?_)
  apply ModSh.Sub.ext
  funext y
  apply eq_bot_iff.mpr
  intro v hv'
  change v = 0
  apply vb_injective hv
  change toGeneric N y (G.subtype y ⟨v,hv'⟩) = _
  rw [← naturality,Subsingleton.elim (toGeneric G.mod y ⟨v,hv'⟩) 0,map_zero,map_zero]

open Intrinsic Global SmallField Adelic
variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (p : X.pt (L (Rational ι) hh)) (hp : p.support = genericPoint X)
  [IsProjective π] (snc : SNC π B)
  (G : (logCotangent π B).Sub) (hG : G.mod.QC) (hG0 : G ≠ ⊥)

include hp snc hG hG0 in
/-- The residue bound for every nonzero quasi-coherent subsheaf.
The determinant and the set of contributing components are derived
from the sheaf, with no choice of a generic basis in the statement. -/
theorem coherent_bound :
    (∃ T, IsDet G.mod T) ∧
    ∀ T, IsDet G.mod T →
      lineHeight p (constants hh π p) T ≤ reduced p (residueSupport G.subtype) := by
  have := snc.smooth
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨P,hP⟩ := IsProjective.exists_isAmple π
  have := hP.compactSpace
  have : AlgebraicGeometry.IsNoetherian X := {}
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨n,hn⟩ := constRdim π
  have hv := (logCotangent.vb snc hn).vb
  have hf : G.mod.FP := ModSh.FP.of_injective G.subtype G.subtype_injective hG hv.fp
  have hr := positive_rank hv G hG0 hf
  refine ⟨det_exists π hf hr,fun T ht => ?_⟩
  obtain ⟨m,⟨b⟩⟩ := rank_basis hf hr
  obtain ⟨v,hi⟩ := ht.inclusion b
  have he : Injective (fibreMap (M := G.mod) G.subtype) := fun _ _ he => Subtype.ext he
  exact mapped_bound hh p hp snc (residueSupport_closed _ snc.isClosed)
    (residueSupport_subset _ snc.isClosed) (supported _) hi
    (v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr he))

variable {K : Type} [Field K] [NumberField K] {Y : Scheme.{0}}
  (ρ : Y ⟶ Sp K) [IsProjective ρ] (f : Y ⟶ X)
  (pb : IsPullback f ρ π (Sp.map (algebraMap ℚ K)))

/-- Exactly the generic points over K at which one of the residue
coefficients remains nonzero. -/
def Counts (φ : M.Hom (logCotangent π B)) (f : Y ⟶ X) (s : Finset Y) : Prop :=
  ∀ y, y ∈ s ↔ Maximal (· ∈ f ⁻¹' B) y ∧
      HasResidue φ (f y) ((maximalIdeal (Y.Os y)).comap (f.mapOs y))

include hp snc pb in
theorem component_sum (φ : M.Hom (logCotangent π B)) :
    ∃ (q : Y.pt (L (fun _ => K) hh)) (s : Finset Y), Counts φ f s ∧
      f.pt q = p.map (Intrinsic.extend hh K) ∧ ρ.pt q = Sp.pt (diagonal hh K) ∧
      reduced p (residueSupport φ) ≤ ∑ y ∈ s, reduced q (closure {y}) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨P,hP⟩ := IsProjective.exists_isAmple π
  have := hP.compactSpace
  have : AlgebraicGeometry.IsNoetherian X := {}
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  obtain ⟨Q,hQ⟩ := IsProjective.exists_isAmple ρ
  have := hQ.compactSpace
  have : AlgebraicGeometry.IsNoetherian Y := {}
  have : Flat f := MorphismProperty.of_isPullback pb.flip inferInstance
  have hx := ArithmeticJacobian.Bridge.generic_avoid snc.isClosed
    (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  have hd : p.support ∉ residueSupport φ := by
    rw [hp]
    exact fun h => hx (residueSupport_subset _ snc.isClosed h)
  have hc := residueSupport_closed φ snc.isClosed
  obtain ⟨s,hs,he⟩ := components (hc.preimage f.continuous)
  obtain ⟨q,hq,he,hc'⟩ := component_bound hh K π p ρ f pb hc hd s
    (fun y => closure {y}) (fun _ _ => isClosed_closure) he
  exact ⟨q,s,fun y => (hs y).trans (baseChange_iff _ snc f),hq,he,hc'⟩

include hp snc hG hG0 pb in
/-- §6, including the construction of both the determinant line
and the list of components over a fixed number field. -/
theorem coherent_components :
    ∃ (q : Y.pt (L (fun _ => K) hh)) (s : Finset Y), Counts G.subtype f s ∧
      f.pt q = p.map (Intrinsic.extend hh K) ∧ ρ.pt q = Sp.pt (diagonal hh K) ∧
      (∃ T, IsDet G.mod T) ∧ ∀ T, IsDet G.mod T →
        lineHeight p (constants hh π p) T ≤ ∑ y ∈ s, reduced q (closure {y}) := by
  obtain ⟨q,s,hs,hq,he,hc⟩ := component_sum hh p hp snc ρ f pb G.subtype
  obtain ⟨ht,hT⟩ := coherent_bound hh p hp snc G hG hG0
  exact ⟨q,s,hs,hq,he,ht,fun T h => (hT T h).trans hc⟩

include hp snc pb in
/-- The rank-one conclusion, directly for a nonzero map. -/
theorem line_components {T : X.Line} (φ : T.toMod.Hom (logCotangent π B)) (hn : φ ≠ 0) :
    ∃ (q : Y.pt (L (fun _ => K) hh)) (s : Finset Y), Counts φ f s ∧
      f.pt q = p.map (Intrinsic.extend hh K) ∧ ρ.pt q = Sp.pt (diagonal hh K) ∧
      lineHeight p (constants hh π p) T ≤ ∑ y ∈ s, reduced q (closure {y}) := by
  have := snc.smooth
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨P,hP⟩ := IsProjective.exists_isAmple π
  have := hP.compactSpace
  have : AlgebraicGeometry.IsNoetherian X := {}
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨n,he⟩ := constRdim π
  have hv : φ (genericPoint X) (1 : X.Fn) ≠ 0 := by
    intro h
    apply hn
    apply ModSh.Hom.ext
    funext y
    apply LinearMap.ext
    intro v
    change φ y v = 0
    apply vb_injective (logCotangent.vb snc he).vb
    rw [← naturality,map_zero]
    let a : X.Fn := toGeneric T.toMod y v
    have e : toGeneric T.toMod y v = a • (1 : X.Fn) := (mul_one a).symm
    change fibreMap φ (1 : X.Fn) = 0 at h
    have ha := map_smul (fibreMap φ) a (1 : X.Fn)
    exact (congrArg (fibreMap φ) e).trans (ha.trans
      ((congrArg (a • ·) h).trans (smul_zero a)))
  obtain ⟨q,s,hs,hq,he,hc⟩ := component_sum hh p hp snc ρ f pb φ
  exact ⟨q,s,hs,hq,he,(line_bound hh p hp snc (residueSupport_closed _ snc.isClosed)
    (residueSupport_subset _ snc.isClosed) φ (supported _) hv).trans hc⟩

end VojtaGVF.Cotangent
