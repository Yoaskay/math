module

public import VojtaGVF.ResidueBound
public import VojtaGVF.ShortBasis
public import VojtaGVF.ModelCount
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.LogFibre

section Tangent
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}
open scoped Matrix
local notation "η" => genericPoint X

/-- The F-linear dual of a stalk after extension by the evaluation map. -/
abbrev DualFibre {X : Scheme.{0}} (M : ModSh X.𝒪) {F : Type} [Field F] (q : X.pt F) :=
  M q.support →ₛₗ[q.evalOs] F

abbrev Tangent (π : X ⟶ Sp K) (D : Set X) {F : Type} [Field F] (q : X.pt F) :=
  DualFibre (logCotangent π D) q

section
variable {R F M : Type} [CommRing R] [Field F] [AddCommGroup M] [Module R M]

/-- Coordinates for tangent vectors with respect to a basis *over the
local ring*. The map evaluates coefficients in the point field. -/
def coordinates (σ : R →+* F) (b : Basis (Fin n) R M) :
    (M →ₛₗ[σ] F) ≃ₗ[F] (Fin n → F) := by
  let f : (M →ₛₗ[σ] F) →ₗ[F] (Fin n → F) := {
    toFun l i := l (b i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply LinearEquiv.ofBijective f
  refine ⟨fun _ _ h => b.ext (fun i => congrFun h i),fun v => ?_⟩
  let g : M →ₛₗ[σ] F := {
    toFun m := ∑ i, σ (b.coord i m) * v i
    map_add' x y := by simp only [map_add,add_mul,Finset.sum_add_distrib]
    map_smul' c x := by simp only [map_smul,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum] }
  refine ⟨g,funext fun i => ?_⟩
  change ∑ j, σ (b.coord j (b i)) * v j = v i
  simp [Basis.coord_apply,Finsupp.single_apply,apply_ite σ]

lemma coordinates_symm (σ : R →+* F) (b : Basis (Fin n) R M) (v : Fin n → F) (i : Fin n) :
    (coordinates σ b).symm v (b i) = v i :=
  congrFun ((coordinates σ b).apply_symm_apply v) i

end

/-- A regular expression at the generic point is an equality of germs
eventually along every generic family. -/
lemma eventually_formula {M : ModSh X.𝒪} {s : M.Raw} {a : Fin n → X.Raw} {t : Fin n → M.Raw}
    (hs : M.RegAt η s) (ha : ∀ i, X.RegAt η (a i)) (ht : ∀ i, M.RegAt η (t i))
    (he : s η = ∑ i, X.atGen (a i) • t i η) :
    ∀ᶠ y in 𝓝 (genericPoint X), s y = ∑ i, a i y • t i y := by
  have hr : M.RegAt η (∑ i, a i • t i) :=
    M.regAt_sum fun i _ => (ha i).smul (M := M) (ht i)
  have eq : s η = (∑ i, a i • t i) η := by rw [Finset.sum_apply]; exact he
  filter_upwards [Sheets.RegAt.eventuallyEq hs hr eq] with y hy
  rw [hy, Finset.sum_apply]
  rfl

omit [IsIntegral X] in
lemma evaluate {M : ModSh X.𝒪} {F : Type} [Field F] (q : X.pt F)
    {s : M.Raw} {a : Fin n → X.Raw}
    (b : Basis (Fin n) (X.Os q.support) (M q.support))
    (he : s q.support = ∑ i, a i q.support • b i)
    (v : Fin n → F) :
    (coordinates q.evalOs b).symm v (s q.support) = (fun i => q.eval (a i)) ⬝ᵥ v := by
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ,coordinates_symm]
  rfl

end Tangent

section TangentBasis
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}
open scoped Matrix
local notation "η" => genericPoint X

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
open logCotangent

def test (π : X ⟶ Sp K) (D : Set X) (m : (boundaryLog D).Raw) :
    (logCotangent π D).Raw := fun y => logCotangent.dlog π D y (m y)

abbrev raw (m : (boundaryLog D).Raw) : X.Raw := (boundaryLog D).raw m

variable {A : Type} [Fintype A] {ι : Type}
  {u : Ultrafilter ι} {H : ι → ℝ} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {x : ∀ i, X.pt (F i)} (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
  (snc : SNC π D) (m : A → (boundaryLog D).Raw)
  (hm : ∀ a, (boundaryLog D).RegAt (genericPoint X) (m a))
  (hn : ∀ a, X.atGen (raw (m a)) ≠ 0)

omit [Fintype A] in
include snc hm hn in
lemma frame_formula [CharZero X.Fn] {l : Fin n → (boundaryLog D).Raw}
    (hl : ∀ i, (boundaryLog D).RegAt η (l i))
    (hz : IsLogChart π D η (fun i => raw (l i) η)) :
    ∃ b : Basis (Fin n) X.Fn Ω[X.Fn⁄ℚ],
      (∀ i, b i = OAI.NumberTheory.Vojta.Geometry.dlog ℚ (X.atGen (raw (l i)))) ∧
      ∀ a, ∀ᶠ y in 𝓝 (genericPoint X), test π D (m a) y = ∑ i,
        genRepr (b.coord i (OAI.NumberTheory.Vojta.Geometry.dlog ℚ
          (X.atGen (raw (m a))))) y • test π D (l i) y := by
  obtain ⟨b,hb⟩ := field_basis hz
  obtain ⟨e,he⟩ := identify snc
  let x (a : A) := OAI.NumberTheory.Vojta.Geometry.dlog ℚ (X.atGen (raw (m a)))
  have eq (i) : e (b i) = test π D (l i) η := by
    have hi := hz.toFn_ne_zero i
    rw [X.toFn_genericPoint] at hi
    rw [hb, X.toFn_genericPoint]
    exact he _ hi
  have H (a) : ∀ᶠ y in 𝓝 (genericPoint X), test π D (m a) y =
      ∑ i, genRepr (b.coord i (x a)) y • test π D (l i) y := by
    apply eventually_formula (M := logCotangent π D)
      (regAt_dlog π D (hm a)) (fun _ => genRepr_reg _) (fun i => regAt_dlog π D (hl i))
    have h := congrArg e (b.sum_repr (x a))
    rw [map_sum] at h
    simp_rw [map_smul, eq] at h
    simp_rw [genRepr_eq,Basis.coord_apply]
    exact (he _ (hn a)).symm.trans h.symm
  refine ⟨b,fun i => ?_,H⟩
  rw [hb,X.toFn_genericPoint]
  rfl

include snc hm hn in
lemma spread_frame [CharZero X.Fn] (hd : π.rdim η = n) :
    ∃ b : Basis (Fin n) X.Fn Ω[X.Fn⁄ℚ],
      ∀ᶠ y in 𝓝 (genericPoint X),
        ∃ t : Basis (Fin n) (X.Os y) (logCotangent π D y),
          ∀ a, test π D (m a) y = ∑ i,
            genRepr (b.coord i (OAI.NumberTheory.Vojta.Geometry.dlog ℚ
              (X.atGen (raw (m a))))) y • t i := by
  obtain ⟨z,hz⟩ := snc.exists_logChart η hd
  obtain ⟨l,hl,rfl⟩ := exists_log_raw snc.nc hz
  obtain ⟨b,_,H⟩ := frame_formula snc m hm hn (l := l) hl hz
  refine ⟨b,?_⟩
  have hc := IsLogChart.eventually (fun i => raw (l i)) hz
    (fun i => X.regAt_𝒪.mp (PrelogSh.raw_regAt (hl i))) snc.nc.isCartier
  filter_upwards [hc,eventually_all.mpr H] with y hy h
  obtain ⟨t,ht⟩ := exists_basis snc.nc (fun i => l i y) hy
  refine ⟨t,fun a => (h a).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (ht i).symm

include hx snc hm hn in
/-- A basis in the actual dual of the logarithmic cotangent fibre. We can
impose one simultaneous set of estimates on any finite collection of
logarithmic sections regular at the generic point. -/
theorem short [IsProper π] (hd : π.rdim η = n) (hh : Tendsto H u atTop)
    (hb : Model.Growth u H x) {r : ℕ} (hr : ∀ i, finrank ℚ (F i) ≤ r) (N : ℕ) :
    ∃ S : ℕ, N ≤ S ∧ ∃ T : ι → ℝ, Tendsto (fun i => T i / H i) u (𝓝 0) ∧
      ∀ᶠ i in u, 0 ≤ T i ∧ ∃ b : Basis (Fin n) (F i) (Tangent π D (x i)),
        Descent.Admissible (fun a => (x i).eval (raw (m a))) S
          (fun j a => b j (test π D (m a) (x i).support)) (T i) := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := π.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ K X.Fn
  obtain ⟨b,he⟩ := spread_frame snc m hm hn hd
  let g : X.Fn →+* Global.L F hh :=
    (Model.genericMap hx).codRestrict _ (fun a => Ultrafield.mk_mem_bddHeight.mpr (hb a))
  let y a := X.atGen (raw (m a))
  let Z (i : ι) a := (x i).eval (raw (m a))
  let L (i : ι) a j := eval x (b.coord j (OAI.NumberTheory.Vojta.Geometry.dlog ℚ (y a))) i
  have hz (a) : Ultrafield.mk (fun i => Z i a) = (g (y a)).val := by
    refine (Ultrafield.mk_eq_mk (y := eval x (y a))).mpr ?_
    exact (eval_eq hx (X.regAt_𝒪.mp (PrelogSh.raw_regAt (hm a))) (f := y a) rfl).mono
      (fun _ h => h.symm)
  obtain ⟨S,hS,T,c,hc,hT⟩ := Descent.short_basis hh hr b y Z L g hz (fun _ _ => rfl) N
  refine ⟨S,hS,T,hT,?_⟩
  filter_upwards [hc,hx.eventually he] with i hi e
  obtain ⟨t,ht⟩ := e
  refine ⟨hi.1,(c i).map (coordinates (x i).evalOs t).symm,?_⟩
  suffices eq : (fun j a => ((c i).map (coordinates (x i).evalOs t).symm) j
      (test π D (m a) (x i).support)) = fun j a => L i a ⬝ᵥ c i j by rw [eq]; exact hi.2
  funext j a
  rw [Basis.map_apply]
  exact evaluate (M := logCotangent π D) (x i) (s := test π D (m a))
    (a := fun k => genRepr (b.coord k (OAI.NumberTheory.Vojta.Geometry.dlog ℚ (y a))))
    t (ht a) (c i j)

end TangentBasis

section FrameCover
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}
local notation "η" => genericPoint X

open logCotangent TopologicalSpace
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

structure ChartAt (π : X ⟶ Sp K) (D : Set X)
    (t : Fin n → (boundaryLog D).Raw) (z : X) : Prop where
  reg : ∀ j, (boundaryLog D).RegAt z (t j)
  chart : IsLogChart π D z (fun j => raw (t j) z)

omit [IsIntegral X] [NumberField K] in
lemma ChartAt.near (h : ChartAt π D t z) (snc : SNC π D) :
    ∀ᶠ y in 𝓝 z, ChartAt π D t y := by
  filter_upwards [eventually_all.mpr fun i => (h.reg i).eventually,
    IsLogChart.eventually _ h.chart (fun i => X.regAt_𝒪.mp
      (PrelogSh.raw_regAt (h.reg i))) snc.nc.isCartier] with y hy he
  exact ⟨hy,he⟩

omit [IsIntegral X] [NumberField K] in
lemma ChartAt.basis (h : ChartAt π D t z) (snc : SNC π D) :
    ∃ b : Basis (Fin n) (X.Os z) (logCotangent π D z), ∀ i, b i = test π D (t i) z :=
  exists_basis snc.nc (fun i => t i z) h.chart

omit [NumberField K] in
lemma ChartAt.generic (h : ChartAt π D t z) (snc : SNC π D) (i : Fin n) :
    (boundaryLog D).RegAt (genericPoint X) (t i) ∧ X.atGen (raw (t i)) ≠ 0 := by
  have h' := at_generic (h.near snc)
  simpa only [X.toFn_genericPoint,X.atGen_apply] using
    And.intro (h'.reg i) (h'.chart.toFn_ne_zero i)

structure Cover (π : X ⟶ Sp K) (D : Set X) (n : ℕ) where
  A : Type
  [finite : Fintype A]
  m : A → Fin n → (boundaryLog D).Raw
  valid : ∀ a, ∃ z, ChartAt π D (m a) z
  cover : ∀ z, ∃ a, ChartAt π D (m a) z

attribute [instance] Cover.finite

omit [IsIntegral X] [NumberField K] in
theorem frame_cover [IsProper π] (snc : SNC π D) (hd : ∀ z, π.rdim z = n) :
    Nonempty (Cover π D n) := by
  classical
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have h (z : X) : ∃ t : Fin n → (boundaryLog D).Raw, ChartAt π D t z := by
    obtain ⟨t,ht⟩ := snc.exists_logChart z (hd z)
    obtain ⟨m,hm,rfl⟩ := exists_log_raw snc.nc ht
    exact ⟨m,hm,ht⟩
  choose t ht using h
  obtain ⟨s,_,hs⟩ := (NoetherianSpace.isCompact (Set.univ : Set X)).elim_nhds_subcover
    (fun z => {y | ChartAt π D (t z) y}) (fun z _ => (ht z).near snc)
  refine ⟨↥s,fun a => t a,fun a => ⟨a,ht a⟩,fun z => ?_⟩
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact ⟨⟨x,hx⟩,h⟩

end FrameCover

section FibreNorm
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

/-- Maximum with the empty maximum taken as zero. -/
def peak (v : Place F) (u : I → F) : ℝ :=
  largest (fun i : Option I => i.elim 0 (fun j => v.abv (u j)))

lemma peak_nonneg (v : Place F) (u : I → F) : 0 ≤ peak v u := le_largest (fun i : Option I => i.elim 0 (fun j => v.abv (u j))) none

lemma le_peak (v : Place F) (u : I → F) (i : I) : v.abv (u i) ≤ peak v u :=
  le_largest (fun i : Option I => i.elim 0 (fun j => v.abv (u j))) (some i)

lemma peak_le {v : Place F} {u : I → F} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, v.abv (u i) ≤ C) : peak v u ≤ C :=
  largest_le (fun i => by cases i with | none => exact hc | some j => exact h j)

lemma peak_prod (v : Place F) (u : I → F) (w : J → F) :
    peak v (fun p : I × J => u p.1 * w p.2) = peak v u * peak v w := by
  apply le_antisymm
  · apply peak_le (mul_nonneg (peak_nonneg ..) (peak_nonneg ..))
    intro p
    rw [map_mul]
    exact mul_le_mul (le_peak ..) (le_peak ..) (v.abv.nonneg _) (peak_nonneg ..)
  · obtain ⟨i,hi⟩ := largest_eq (fun i : Option I => i.elim 0 (fun j => v.abv (u j)))
    obtain ⟨j,hj⟩ := largest_eq (fun j : Option J => j.elim 0 (fun k => v.abv (w k)))
    change peak v u = _ at hi
    change peak v w = _ at hj
    rw [hi,hj]
    rcases i with _|i
    · rw [Option.elim_none,zero_mul]; exact peak_nonneg ..
    rcases j with _|j
    · rw [Option.elim_none,mul_zero]; exact peak_nonneg ..
    rw [Option.elim_some,Option.elim_some,← map_mul]
    exact le_peak v (fun p : I × J => u p.1 * w p.2) (i,j)

def size (s : I → M.Raw) (x : X.pt F) (v : Place F) (l : DualFibre M x) :=
  peak v fun i => l (s i x.support)

def norm (a : J → X.Raw) (s : I → M.Raw) (x : X.pt F) (v : Place F) (l : DualFibre M x) :=
  size s x v l / peak v (x.eval ∘ a)

def twisted (a : J → X.Raw) (s : I → M.Raw) (p : J × I) : M.Raw :=
  a p.1 • s p.2

lemma size_twisted (a : J → X.Raw) (s : I → M.Raw) (x : X.pt F)
    (v : Place F) (l : DualFibre M x) :
    size (twisted a s) x v l = peak v (x.eval ∘ a) * size s x v l := by
  rw [size,size,← peak_prod]
  apply congrArg (peak v)
  funext p
  exact LinearMap.map_smulₛₗ l _ _

lemma peak_pos {a : J → X.Raw} (ha : P.Generates a) (x : X.pt F) (v : Place F) :
    0 < peak v (x.eval ∘ a) := by
  obtain ⟨j,hj⟩ := ha.exists_isUnit x.support
  exact lt_of_lt_of_le (v.abv.pos (hj.map x.evalOs).ne_zero) (le_peak v (x.eval ∘ a) j)

/-- The same generators as in the two maxima of the norm in §7. -/
structure System (M : ModSh X.𝒪) (P : X.Line) (s : I → M.Raw) : Prop where
  reg : ∀ i z, M.TwRegAt P z (s i)
  generate : ∀ z : X, Submodule.span (X.Os z) (Set.range fun i => s i z) = ⊤

def frame (π : X ⟶ Sp K) (D : Set X) (t : Fin n → (boundaryLog D).Raw) :=
  fun j => test π D (t j)

end FibreNorm

section FrameNorm
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → M.Raw}

def triangle (n : ℕ) : PlaceBound :=
  Finsupp.single none (Real.log (n+1))

lemma sum_est (v : Place F) (u : I → F) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, v.abv (u i) ≤ C) :
    v.abv (∑ i, u i) ≤ Real.exp (triangle (Fintype.card I) v.base) * C := by
  cases v with
  | fin w =>
    simp only [triangle,Place.base_fin,Finsupp.single_apply,reduceCtorEq,ite_false,
      Real.exp_zero,one_mul]
    exact Descent.sum_le w u hc h
  | inf w =>
    rw [triangle,Place.base_inf,Finsupp.single_eq_same,Real.exp_log (by positivity)]
    refine ((Place.inf w).abv.sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ C (fun i _ => h i)).trans ?_
    rw [Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc

omit [NumberField K] [Fintype J] in
/-- A frame times the generators of the twisting line spans every
twisted stalk where it is a frame. -/
lemma frame_span (ha : P.Generates a) (snc : SNC π D) (ht : ChartAt π D t z) :
    Submodule.span (X.Os z)
      (Set.range fun i => twisted a (frame π D t) i z) = ⊤ := by
  obtain ⟨b,hb⟩ := ht.basis snc
  obtain ⟨j,hj⟩ := ha.exists_isUnit z
  refine top_unique ?_
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨u,hu⟩ := hj.exists_left_inv
  have h := congrArg (· • b i) hu
  rw [mul_smul,one_smul] at h
  rw [← h,hb i]
  exact Submodule.smul_mem _ u (Submodule.subset_span ⟨(j,i),rfl⟩)

lemma near_sum {r : M.Raw} (hs : ∀ i, M.TwRegAt P z (s i))
    (hr : M.TwRegAt P z r) (h : Submodule.span (X.Os z) (Set.range fun i => s i z) = ⊤) :
    ∃ b : I → X.Raw, (∀ i, X.RegAt z (b i)) ∧
      ∀ᶠ y in 𝓝 z, r y = ∑ i, b i y • s i y := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (X.Os z)
    (v := fun i => s i z) (x := r z)).mp (by rw [h]; trivial)
  choose b hb he using fun i => X.exists_regAt (c i)
  have hsum : M.TwRegAt P z (∑ i, b i • s i) :=
    (M.twist P).regAt_sum (fun i _ => (hb i).smul (M := M.twist P) (hs i))
  have eq : r z = (∑ i, b i • s i) z := by
    rw [Finset.sum_apply]
    change r z = ∑ i, b i z • s i z
    simp_rw [he]
    exact hc.symm
  refine ⟨b,hb,?_⟩
  filter_upwards [Sheets.RegAt.eventuallyEq hr hsum eq] with y hy
  rw [hy,Finset.sum_apply]
  rfl

variable {ι : Type} {u : Ultrafilter ι} {E : ι → Type}
  [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  {x : ∀ i, X.pt (E i)} {w : ∀ i, Place (E i)}

lemma near_bound (hc : IsCenter u x w z) {r : M.Raw}
    (hs : ∀ i, M.TwRegAt P z (s i)) (hr : M.TwRegAt P z r)
    (h : Submodule.span (X.Os z) (Set.range fun i => s i z) = ⊤) :
    ∃ C : PlaceBound, ∀ᶠ i in u, ∀ l : DualFibre M (x i),
      (w i).abv (l (r (x i).support)) ≤ Real.exp (C (w i).base) * size s (x i) (w i) l := by
  obtain ⟨b,hb,he⟩ := near_sum (M := M) hs hr h
  choose B hB using fun i => hc.upper (hb i)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range B
  refine ⟨triangle (Fintype.card I) + C,?_⟩
  filter_upwards [hc.support.eventually he,eventually_all.mpr hB] with i hi hi' l
  rw [hi,map_sum,Finsupp.add_apply,Real.exp_add,mul_assoc]
  refine sum_est (w i) _ (mul_nonneg (Real.exp_pos _).le (peak_nonneg ..)) fun j => ?_
  rw [LinearMap.map_smulₛₗ,smul_eq_mul,map_mul]
  exact mul_le_mul ((hi' j).trans (Real.exp_le_exp.mpr (hC (Set.mem_range_self j) _)))
    (le_peak (w i) (fun k => l (s k (x i).support)) j) ((w i).abv.nonneg _)
    (Real.exp_pos _).le

lemma near_size (hc : IsCenter u x w z) {r : J → M.Raw}
    (hs : ∀ i, M.TwRegAt P z (s i)) (hr : ∀ j, M.TwRegAt P z (r j))
    (h : Submodule.span (X.Os z) (Set.range fun i => s i z) = ⊤) :
    ∃ C : PlaceBound, ∀ᶠ i in u, ∀ l : DualFibre M (x i),
      size r (x i) (w i) l ≤ Real.exp (C (w i).base) * size s (x i) (w i) l := by
  choose B hB using fun j => near_bound hc hs (hr j) h
  obtain ⟨C,hC⟩ := Finite.bddAbove_range B
  refine ⟨C,?_⟩
  filter_upwards [eventually_all.mpr hB] with i hi l
  refine peak_le (mul_nonneg (Real.exp_pos _).le (peak_nonneg ..)) fun j => ?_
  exact (hi j l).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hC (Set.mem_range_self j) _)) (peak_nonneg ..))

end FrameNorm

end VojtaGVF.LogFibre
