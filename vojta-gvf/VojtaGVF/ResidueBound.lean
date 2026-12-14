module

public import VojtaGVF.Reflexive
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LogCotangent
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

section LogFibre
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
namespace VojtaGVF.LogFibre

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}
local notation "η" => genericPoint X

instance genericModule (M : ModSh X.𝒪) : Module X.Fn (M (genericPoint X)) :=
  M.instModule _

variable [CharZero X.Fn]
open logCotangent

private lemma change_base (K F : Type) [Field K] [NumberField K] [Field F]
    [CharZero F] [Algebra K F] :
    ∃ u : Ω[F⁄K] ≃ₗ[F] Ω[F⁄ℚ], ∀ x : F,
      u (OAI.NumberTheory.Vojta.Geometry.dlog K x) = OAI.NumberTheory.Vojta.Geometry.dlog ℚ x := by
  have := Algebra.FormallyUnramified.of_isSeparable ℚ K
  have hi : Function.Injective (KaehlerDifferential.map ℚ K F F) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := (exact_mapBaseChange_map ℚ K F x).mp hx
    rw [Subsingleton.elim a 0,map_zero]
  let e := LinearEquiv.ofBijective (KaehlerDifferential.map ℚ K F F) ⟨hi,map_surjective _ _ _⟩
  refine ⟨e.symm,fun x => e.symm_apply_eq.mpr ?_⟩
  change x⁻¹ • KaehlerDifferential.D K F x =
    KaehlerDifferential.map ℚ K F F (x⁻¹ • KaehlerDifferential.D ℚ F x)
  rw [map_smul,map_D]
  rfl

lemma field_basis {t : Fin n → X.Os z} (h : IsLogChart π D z t) :
    ∃ b : Basis (Fin n) X.Fn Ω[X.Fn⁄ℚ],
      ∀ i, b i = OAI.NumberTheory.Vojta.Geometry.dlog ℚ (X.toFn z (t i)) := by
  let : Algebra K X.Fn := π.spFn.toAlgebra
  obtain ⟨u,hu⟩ := change_base K X.Fn
  obtain ⟨b,hb⟩ := h.dlog_basis
  refine ⟨b.map u,fun i => ?_⟩
  rw [Basis.map_apply,hb]
  exact hu _

omit [IsIntegral X] [CharZero X.Fn] [NumberField K] in
private lemma chart_map (π : X ⟶ Sp K) (D : Set X) (x : X) :
    letI := (π.spOs x).toAlgebra
    ∃ u : Ω[X.Os x⁄K] →ₗ[X.Os x] logCotangent π D x,
      ∀ a, u (KaehlerDifferential.D K (X.Os x) a) = dx π D x a := by
  let := (π.spOs x).toAlgebra
  have hh (a : K) : dx π D x (π.spOs x a) = 0 := by
    rw [← inclusion_dx]
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [π.spOs_apply,e,π.rawMap_apply,cotangent.dx_rel]
    exact map_zero ((inclusion π D).stalkOs x)
  exact Diff.exists_ofKaehler (B := X.Os x) (A := K) (E := (family π D).diff.stalk x) hh

private lemma exists_map (π : X ⟶ Sp K) (D : Set X) :
    ∃ u : Ω[X.Fn⁄ℚ] →ₗ[X.Fn] logCotangent π D (genericPoint X),
      ∀ m : MonoidAt D η, (α D η m : X.Fn) ≠ 0 →
        u (OAI.NumberTheory.Vojta.Geometry.dlog ℚ (α D η m : X.Fn)) = logCotangent.dlog π D η m := by
  let := π.spFn.toAlgebra
  obtain ⟨u,hu⟩ : ∃ u : Ω[X.Fn⁄K] →ₗ[X.Fn] logCotangent π D η,
      ∀ x, u (KaehlerDifferential.D K X.Fn x) = dx π D η x :=
    chart_map π D η
  refine ⟨u.comp (KaehlerDifferential.map ℚ K X.Fn X.Fn),fun m hm => ?_⟩
  let x : X.Fn := α D η m
  change u (KaehlerDifferential.map ℚ K X.Fn X.Fn (x⁻¹ • KaehlerDifferential.D ℚ X.Fn x)) = _
  rw [map_smul,map_D,map_smul,hu]
  change x⁻¹ • dx π D η (α D η m) = _
  rw [dx_α]
  exact inv_smul_smul₀ hm _

/-- Identification of the generic fibre of the logarithmic cotangent
sheaf, fixing the image of every logarithmic generator. -/
theorem identify (h : SNC π D) :
    ∃ e : Ω[X.Fn⁄ℚ] ≃ₗ[X.Fn] logCotangent π D (genericPoint X),
      ∀ m : MonoidAt D η, (α D η m : X.Fn) ≠ 0 →
        e (OAI.NumberTheory.Vojta.Geometry.dlog ℚ (α D η m : X.Fn)) = logCotangent.dlog π D η m := by
  obtain ⟨u,hu⟩ := exists_map π D
  obtain ⟨t,ht⟩ := h.exists_logChart η rfl
  obtain ⟨m,_,rfl⟩ := exists_log_raw h.nc ht
  obtain ⟨e,he⟩ := field_basis ht
  obtain ⟨b,hb⟩ : ∃ b : Basis _ X.Fn (logCotangent π D η),
      ∀ i, b i = logCotangent.dlog π D η (m i η) := exists_basis h.nc (fun i => m i η) ht
  let v := e.equiv b (Equiv.refl _)
  have eq : v.toLinearMap = u := by
    apply e.ext
    intro i
    have hi := ht.toFn_ne_zero i
    rw [X.toFn_genericPoint] at hi
    change v (e i) = u (e i)
    rw [show v (e i) = _ from e.equiv_apply i b (Equiv.refl _),hb,he,
      X.toFn_genericPoint]
    exact (hu _ hi).symm
  exact ⟨v,fun m hm => (DFunLike.congr_fun eq _).trans (hu m hm)⟩

end VojtaGVF.LogFibre

end LogFibre

section Generization
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
namespace VojtaGVF.LogFibre

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}
local notation "η" => genericPoint X

variable {M : ModSh X.𝒪}

lemma at_generic {P : X → Prop} (h : ∀ᶠ x in 𝓝 z, P x) : P (genericPoint X) := by
  have hg : genericPoint X ⤳ z := (genericPoint_spec X).specializes trivial
  exact (h.filter_mono hg).self_of_nhds

def extend (M : ModSh X.𝒪) (z : X) (x : M z) :=
  (M.exists_regAt x).choose η

private lemma extend_reg {s : M.Raw} (h : M.RegAt z s) : extend M z (s z) = s η := by
  obtain ⟨hs,he⟩ := (M.exists_regAt (s z)).choose_spec
  exact at_generic (Sheets.RegAt.eventuallyEq hs h he)

/-- The specialization of stalks in the direction of the generic point. -/
def toGeneric (M : ModSh X.𝒪) (z : X) : M z →ₛₗ[X.toFn z] M (genericPoint X) where
  toFun := extend M z
  map_add' x y := by
    obtain ⟨s,hs,rfl⟩ := M.exists_regAt x
    obtain ⟨t,ht,rfl⟩ := M.exists_regAt y
    rw [extend_reg hs,extend_reg ht]
    exact extend_reg (M := M) (hs.add ht)
  map_smul' c x := by
    obtain ⟨s,hs,rfl⟩ := M.exists_regAt x
    obtain ⟨t,ht,rfl⟩ := X.exists_regAt c
    rw [extend_reg hs,ht.toFn]
    exact extend_reg (M := M) (ht.smul (M := M) hs)

lemma toGeneric_apply {s : M.Raw} (h : M.RegAt z s) : toGeneric M z (s z) = s η :=
  extend_reg h

def fibreMap {N : ModSh X.𝒪} (f : M.Hom N) :
    M (genericPoint X) →ₗ[X.Fn] N (genericPoint X) := f _

lemma naturality {N : ModSh X.𝒪} (f : M.Hom N) (z : X) (x : M z) :
    fibreMap f (toGeneric M z x) = toGeneric N z (f z x) := by
  obtain ⟨s,hs,rfl⟩ := M.exists_regAt x
  rw [toGeneric_apply (M := M) hs]
  exact (toGeneric_apply (M := N) (f.regAt hs)).symm

lemma line_frame (T : X.Line) (z : X) :
    toGeneric T.toMod z (1 : X.Os z) = ((T.coeff z)⁻¹ : X.Fn) := by
  obtain ⟨s,hs,he⟩ := T.toMod.exists_regAt (x := z) (1 : X.Os z)
  have h : T.RegAt z s := hs
  have e := h.toFn
  rw [he,map_one] at e
  have ht := toGeneric_apply (M := T.toMod) hs
  rw [he] at ht
  have eq := eq_inv_of_mul_eq_one_right e.symm
  exact ht.trans eq

open logCotangent

/-- The expression of log differentials as rational forms is compatible
with restriction from *every* local chart to the generic point. -/
lemma toGeneric_dlog (m : MonoidAt D z) :
    ∃ t : MonoidAt D (genericPoint X),
      α D η t = X.toFn z (α D z m) ∧
      toGeneric (logCotangent π D) z (logCotangent.dlog π D z m) =
        logCotangent.dlog π D η t := by
  obtain ⟨s,hs,rfl⟩ := (boundaryLog D).exists_regAt m
  have h := X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)
  exact ⟨s _,h.toFn.symm,toGeneric_apply (M := logCotangent π D) (regAt_dlog π D hs)⟩

end VojtaGVF.LogFibre

end Generization

section SheafDeterminant
open Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
namespace VojtaGVF.Cotangent

variable {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn] {π : X ⟶ Sp ℚ}
  {y : X} {n r : ℕ} {z : Fin n → X.Os y} {B D : Set X}
  {T : X.Line} {w : Fin r → Ω[X.Fn⁄ℚ]}

open LogFibre
open logCotangent
variable {M : ModSh X.𝒪} {φ : M.Hom (logCotangent π B)}
  {v : Fin r → M (genericPoint X)}
local notation "η" => genericPoint X

/-- Vanishing of residues along the omitted generic branches. In a
logarithmic frame this is reduction of the coefficient of dlog tᵢ
modulo the corresponding minimal prime of the reduced boundary. -/
def ResiduesSupportedOn (D : Set X) (φ : M.Hom (logCotangent π B)) : Prop :=
  ∀ y ∉ D, ∀ (n : ℕ) (m : Fin n → MonoidAt B y),
    IsLogChart π B y (α B y ∘ m) →
    ∀ b : Basis (Fin n) (X.Os y) (logCotangent π B y),
    (∀ i, b i = logCotangent.dlog π B y (m i)) →
    ∀ P ∈ ((boundaryIdeal B).stalk y).minimalPrimes, ∀ i, α B y (m i) ∈ P →
      ∀ x : M y, Ideal.Quotient.mk P (b.coord i (φ y x)) = 0

/-- On each stalk the generating section of T belongs to the double
dual of the r-th exterior power of M in the given generic frame v. -/
def DetInclusion (T : X.Line) (v : Fin r → M (genericPoint X)) : Prop :=
  ∀ y, InDet (toGeneric M y) ((T.coeff y)⁻¹ • Wedge.wedge X.Fn r v)

omit [CharZero X.Fn] in
lemma line_map (T : X.Line) : DetInclusion (M := T.toMod) T
    (fun _ : Fin 1 => (1 : X.Fn)) := by
  intro y
  let a : Fin 1 → T.toMod y := fun _ => (1 : X.Os y)
  have h := inDet_image (f := toGeneric T.toMod y) (Wedge.wedge (X.Os y) 1 a)
  rw [Wedge.mapₛₗ_wedge] at h
  let v : Fin 1 → T.toMod η := fun _ => (1 : X.Fn)
  have he := AlternatingMap.map_smul_univ (Wedge.wedge X.Fn 1) (fun _ => (T.coeff y)⁻¹) v
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] at he
  have eq : toGeneric T.toMod y ∘ a = fun i => (T.coeff y)⁻¹ • v i := by
    funext i
    exact (line_frame T y).trans (mul_one ((T.coeff y)⁻¹ : X.Fn)).symm
  rw [eq,he] at h
  exact h

variable (e : Ω[X.Fn⁄ℚ] ≃ₗ[X.Fn] logCotangent π B (genericPoint X))
  (he : ∀ t : MonoidAt B (genericPoint X), (α B (genericPoint X) t : X.Fn) ≠ 0 →
    e (OAI.NumberTheory.Vojta.Geometry.dlog ℚ (α B (genericPoint X) t : X.Fn)) =
      logCotangent.dlog π B (genericPoint X) t)

include he in
lemma chart_image (m : MonoidAt B y) (h : X.toFn y (α B y m) ≠ 0) :
    e.symm (toGeneric (logCotangent π B) y (logCotangent.dlog π B y m)) =
      OAI.NumberTheory.Vojta.Geometry.dlog ℚ (X.toFn y (α B y m)) := by
  obtain ⟨t,ht,hu⟩ := toGeneric_dlog (π := π) m
  rw [hu,LinearEquiv.symm_apply_eq]
  have hn : (α B η t : X.Fn) ≠ 0 := ht.trans_ne h
  exact ((congrArg (fun x : X.Fn => e (OAI.NumberTheory.Vojta.Geometry.dlog ℚ x))
    ht.symm).trans (he t hn)).symm

include he in
lemma ResiduesSupportedOn.stalk (hg : ResiduesSupportedOn D φ) (snc : SNC π B)
    (hz : IsLogChart π B y z) :
    LogStalk z B D (((e.symm.toLinearMap).comp (fibreMap φ)).comp (toGeneric M y)) := by
  obtain ⟨m,_,rfl⟩ := exists_log_raw snc.nc hz
  obtain ⟨b,hb⟩ := exists_basis snc.nc (fun i => m i y) hz
  intro x
  refine ⟨fun i => b.coord i (φ y x),?_,fun hy P hp i hi =>
    Ideal.Quotient.eq_zero_iff_mem.mp (hg y hy n _ hz b hb P hp i hi x)⟩
  conv_lhs =>
    rw [LinearMap.comp_apply,LinearMap.comp_apply,naturality,
      ← b.sum_repr (φ y x),map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ,map_smul,hb]
  exact congrArg ((X.toFn y (b.coord i (φ y x))) • ·)
    (chart_image e he _ (hz.toFn_ne_zero i))

set_option maxHeartbeats 650000 in
lemma DetInclusion.regular (snc : SNC π B) (hg : ResiduesSupportedOn D φ)
    (h : DetInclusion (M := M) T v) (hv : LinearIndependent X.Fn (fibreMap φ ∘ v)) :
    ∃ w : Fin r → Ω[X.Fn⁄ℚ], LinearIndependent X.Fn w ∧ LogSection T D w := by
  obtain ⟨u,hu⟩ := identify snc
  let f := u.symm.toLinearMap.comp (fibreMap φ)
  refine ⟨f ∘ v,hv.map' u.symm.toLinearMap (LinearMap.ker_eq_bot.mpr u.symm.injective),?_⟩
  intro y
  obtain ⟨t,ht⟩ := snc.exists_logChart y rfl
  have hi := (h y).map f
  rw [map_smul,Wedge.map_wedge] at hi
  exact (hg.stalk u hu snc ht).exterior ht hi

end VojtaGVF.Cotangent

end SheafDeterminant

section ResidueBound
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
namespace VojtaGVF.Cotangent

variable {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn] {π : X ⟶ Sp ℚ} [IsProjective π]
  {y : X} {n r : ℕ} {z : Fin n → X.Os y} {B D : Set X}
  {T : X.Line} {w : Fin r → Ω[X.Fn⁄ℚ]}

open Intrinsic Global SmallField Adelic
variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (p : X.pt (L (Rational ι) hh)) (hp : p.support = genericPoint X)

include hp in
theorem residue_bound (snc : SNC π B) (hD : IsClosed D) (hsub : D ⊆ B)
    (hw : LinearIndependent X.Fn w) (h : Residues π B D T w) :
    lineHeight p (constants hh π p) T ≤ reduced p D := by
  have hx := ArithmeticJacobian.Bridge.generic_avoid snc.isClosed
    (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  exact slope π (equations π hD).some hh p hp (fun hd => hx (hsub hd)) hw h.regular

open LogFibre

include hp in
theorem mapped_bound (snc : SNC π B) (hD : IsClosed D) (hsub : D ⊆ B)
    {M : ModSh X.𝒪} {φ : M.Hom (logCotangent π B)} {v : Fin r → M (genericPoint X)}
    (hg : ResiduesSupportedOn D φ) (h : DetInclusion T v)
    (hv : LinearIndependent X.Fn (fibreMap φ ∘ v)) :
    lineHeight p (constants hh π p) T ≤ reduced p D := by
  obtain ⟨w,hw,hs⟩ := h.regular snc hg hv
  have hx := ArithmeticJacobian.Bridge.generic_avoid snc.isClosed
    (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  exact slope π (equations π hD).some hh p hp (fun hn => hx (hsub hn)) hw hs

include hp in
theorem line_bound (snc : SNC π B) (hD : IsClosed D) (hsub : D ⊆ B)
    (φ : T.toMod.Hom (logCotangent π B)) (hg : ResiduesSupportedOn D φ)
    (hv : φ (genericPoint X) (1 : X.Fn) ≠ 0) :
    lineHeight p (constants hh π p) T ≤ reduced p D :=
  mapped_bound hh p hp snc hD hsub hg (line_map T) (linearIndependent_unique_iff.mpr hv)

instance subModule {M : ModSh X.𝒪} (G : M.Sub) :
    Module X.Fn (G.mod (genericPoint X)) := genericModule G.mod

include hp in
/-- The geometric-component form of §6, expressed in local determinant
and residue data. The selected components may be defined over any fixed
number field. Their normalized counts use that field. -/
theorem geometric_bound (snc : SNC π B) (hD : IsClosed D) (hsub : D ⊆ B)
    (G : (logCotangent π B).Sub) (b : Basis (Fin r) X.Fn (G.mod (genericPoint X)))
    (hg : ResiduesSupportedOn D G.subtype) (h : DetInclusion (M := G.mod) T b)
    {K : Type} [Field K] [NumberField K] {Y : Scheme.{0}}
    (ρ : Y ⟶ Sp K) [IsProjective ρ] (f : Y ⟶ X)
    (pb : IsPullback f ρ π (Sp.map (algebraMap ℚ K)))
    (s : Finset I) (Z : I → Set Y) (hc : ∀ i ∈ s, IsClosed (Z i))
    (hs : f ⁻¹' D = ⋃ i ∈ s, Z i) :
    ∃ q : Y.pt (L (fun _ => K) hh), f.pt q = p.map (Intrinsic.extend hh K) ∧
      ρ.pt q = Sp.pt (diagonal hh K) ∧
      lineHeight p (constants hh π p) T ≤ ∑ i ∈ s, reduced q (Z i) := by
  have hx := ArithmeticJacobian.Bridge.generic_avoid snc.isClosed
    (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  have hd : p.support ∉ D := by rw [hp]; exact fun hn => hx (hsub hn)
  obtain ⟨q,hq,he,hc'⟩ := component_bound hh K π p ρ f pb hD hd s Z hc hs
  have hi : Function.Injective (fibreMap (M := G.mod) G.subtype) := fun _ _ he => Subtype.ext he
  have h' := mapped_bound hh p hp snc hD hsub hg h
    (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hi))
  exact ⟨q,hq,he,h'.trans hc'⟩

end VojtaGVF.Cotangent

end ResidueBound
