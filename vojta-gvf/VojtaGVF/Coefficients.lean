module

public import VojtaGVF.Constants
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Monomial

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open Module KaehlerDifferential

namespace VojtaGVF.Coefficients

section Basis

variable {H k F I : Type} [Field H] [Field k] [Field F] [CharZero H] [CharZero k]
  [CharZero F] [Algebra H F] [Algebra k F]
open Set

/-- Keep as ground field the constants of a transcendence basis of F/H.
The coordinates from H then form a full transcendence basis. This works
even if the field of small functions k has infinite transcendence degree. -/
theorem coefficient_basis
    (h : Algebra.IsAlgebraic (Algebra.adjoin H (range (algebraMap k F))) F)
    {x : I → H} (hx : IsTranscendenceBasis ℚ x) :
    ∃ C : IntermediateField ℚ k, IsTranscendenceBasis C (algebraMap H F ∘ x) := by
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R := H) (range (algebraMap k F))
  choose w hw using fun i : s => hs i.property
  have e : algebraMap k F ∘ w = ((↑) : s → F) := funext hw
  rw [← e] at hb
  let y := algebraMap H F ∘ x
  have hf := hx.sumElim_comp hb
  let R := Algebra.adjoin ℚ (range w)
  refine ⟨IntermediateField.adjoin ℚ (range w),
    IntermediateField.isTranscendenceBasis_adjoin_iff.mpr ?_⟩
  apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
  constructor
  · let A := Algebra.adjoin ℚ (range (algebraMap k F ∘ w))
    have hf' : AlgebraicIndependent ℚ (Sum.elim y (algebraMap k F ∘ w)) := by
      convert hf.1.comp (Equiv.sumComm I s) (Equiv.sumComm I s).injective using 1
      funext i
      cases i <;> rfl
    have ha : AlgebraicIndependent A y := (AlgebraicIndependent.sumElim_iff.mp hf').2
    have hs' : R ≤ A.comap (IsScalarTower.toAlgHom ℚ k F) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact Algebra.subset_adjoin ⟨i,rfl⟩
    let g : R →+* A := ((algebraMap k F).comp R.val.toRingHom).codRestrict A (fun x => hs' x.2)
    exact AlgebraicIndependent.of_ringHom_of_comp_eq g (RingHom.id F) ha
      (fun _ _ he => Subtype.ext ((algebraMap k F).injective (congrArg Subtype.val he))) rfl
  · have ha := hf.isAlgebraic
    rw [Sum.elim_range,Set.range_comp (algebraMap k F),
      Algebra.adjoin_algebraMap_image_union_eq_adjoin_adjoin] at ha
    exact ha

end Basis

section Mixed

open Marked
variable {C k F I J : Type} [Field C] [Field k] [Field F]
  [Algebra C k] [Algebra k F] [Algebra C F] [IsScalarTower C k F]
  [CharZero F]
  {x : I → F} {t : J → k} (hx : IsTranscendenceBasis k x)
  (ht : IsTranscendenceBasis C t)

private lemma first_row (i : I) (v : Ω[F⁄C]) :
    (kaehlerBasis (ht.sumElim_comp hx)).repr v (.inl i) =
      (kaehlerBasis hx).repr (KaehlerDifferential.map C k F F v) i := by
  classical
  let A := kaehlerBasis (ht.sumElim_comp hx)
  have h : A.coord (.inl i) =
      ((kaehlerBasis hx).coord i).comp (KaehlerDifferential.map C k F F) := by
    apply A.ext
    intro j
    rw [Basis.coord_apply,Basis.repr_self,LinearMap.comp_apply,Basis.coord_apply]
    cases j with
    | inl j =>
      rw [show A _ = _ from kaehlerBasis_apply (ht.sumElim_comp hx) (Sum.inl j),map_D]
      change _ = (kaehlerBasis hx).repr (KaehlerDifferential.D k F (x j)) i
      rw [← kaehlerBasis_apply hx,Basis.repr_self]
      simp [Finsupp.single_apply]
    | inr j =>
      simp [A,kaehlerBasis_apply,map_D]
  exact DFunLike.congr_fun h v

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Projection of a top exterior power onto the part with all relative
directions. The last columns differentiate only the chosen coefficients. -/
theorem mixed_det (z : I → F) :
    (kaehlerBasis (ht.sumElim_comp hx)).det
        (Sum.elim (fun i => dlog C (z i))
          (fun j => KaehlerDifferential.D C F (algebraMap k F (t j)))) =
      relative hx z := by
  let A := kaehlerBasis (ht.sumElim_comp hx)
  let q := Sum.elim (fun i => dlog C (z i)) (fun j => A (Sum.inr j))
  have eq : (fun j => KaehlerDifferential.D C F (algebraMap k F (t j))) =
      fun j => A (Sum.inr j) := by
    funext j
    rw [show A _ = _ from kaehlerBasis_apply (ht.sumElim_comp hx) (Sum.inr j)]
    rfl
  rw [eq]
  let B := (kaehlerBasis hx).toMatrix (fun i => dlog k (z i))
  have h : A.toMatrix q = Matrix.fromBlocks B 0 (A.toMatrix q).toBlocks₂₁ 1 := by
    ext (i|i) (j|j)
    · simp only [A,q,B,Matrix.fromBlocks_apply₁₁,Basis.toMatrix_apply,Sum.elim_inl]
      rw [first_row hx ht,dlog,map_smul,map_D]
      rfl
    · simp [q,Basis.toMatrix_apply]
    · rfl
    · simp [q,Basis.toMatrix_apply,Finsupp.single_apply,Matrix.one_apply,eq_comm]
  change A.det q = (kaehlerBasis hx).det _
  rw [Basis.det_apply,h,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  rfl

end Mixed

section Local

variable {C k F R I J : Type} [Field C] [Field k] [Field F] [CommRing R]
  [Algebra C k] [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F]
  [Algebra C R] [Algebra C F] [IsScalarTower C k R] [IsScalarTower C R F]
  [CharZero k] [Fintype I] [Fintype J]
  {z : I → R} {t : J → k} (hz : (algebraMap k R).FormalChart z)
  (ht : IsTranscendenceBasis C t)

open TensorProduct

include hz ht in
private lemma regular (N : Submodule R Ω[F⁄C])
    (hN : ∀ i, dlog C (algebraMap R F (z i)) ∈ N)
    (hT : ∀ j, KaehlerDifferential.D C F (algebraMap k F (t j)) ∈ N)
    (v : R) :
    KaehlerDifferential.D C F (algebraMap R F v) ∈ N := by
  let a := hz.basis.repr (KaehlerDifferential.D k R v)
  let q := ∑ i, a i • KaehlerDifferential.D C R (z i)
  let φ := KaehlerDifferential.map C C R F
  have hq : KaehlerDifferential.map C k R R q = KaehlerDifferential.D k R v := by
    simpa only [q,map_sum,map_smul,map_D,show ∀ a, algebraMap R R a = a from fun _ => rfl,
      hz.basis_apply,a] using hz.basis.sum_repr (KaehlerDifferential.D k R v)
  have hq' : φ q ∈ N := by
    unfold q
    rw [map_sum]
    refine N.sum_mem fun i _ => ?_
    rw [map_smul]
    apply N.smul_mem
    rw [show φ _ = _ from map_D C C R F (z i), ← self_smul_dlog, IsScalarTower.algebraMap_smul]
    exact N.smul_mem _ (hN i)
  have e : KaehlerDifferential.map C k R R (KaehlerDifferential.D C R v - q) = 0 := by
    rw [map_sub,map_D,hq]
    exact sub_self _
  obtain ⟨u,hu⟩ := (exact_mapBaseChange_map C k R _).mp e
  have hr : φ (mapBaseChange C k R u) ∈ N := by
    clear hu
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add]; exact N.add_mem ha hb
    | tmul r d =>
      rw [mapBaseChange_tmul,map_smul]
      apply N.smul_mem
      rw [← (kaehlerBasis ht).sum_repr d,map_sum,map_sum]
      refine N.sum_mem fun j _ => ?_
      rw [map_smul, ← IsScalarTower.algebraMap_smul R, map_smul]
      apply N.smul_mem
      rw [kaehlerBasis_apply,map_D,show φ _ = _ from map_D C C R F _,
        ← IsScalarTower.algebraMap_apply]
      exact hT j
  rw [hu,map_sub] at hr
  rw [← map_D C C R F]
  exact (sub_add_cancel _ _ : φ (KaehlerDifferential.D C R v) - φ q + φ q = _) ▸
    N.add_mem hr hq'

include hz ht in
/-- For a boundary monomial times a unit, its absolute dlog belongs to
the local span of chart dlogs and the differentials of the coefficients. -/
theorem monomial_mem {v : R} {n : I → ℕ} (hv : Associated v (∏ i, z i ^ n i)) :
    dlog C (algebraMap R F v) ∈ Submodule.span R (Set.range (Sum.elim
      (fun i => dlog C (algebraMap R F (z i)))
      (fun j => KaehlerDifferential.D C F (algebraMap k F (t j))))) := by
  let N := Submodule.span R (Set.range (Sum.elim
      (fun i => dlog C (algebraMap R F (z i)))
      (fun j => KaehlerDifferential.D C F (algebraMap k F (t j)))))
  let P : Submonoid F :=
    { carrier := {a | dlog C a ∈ N}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change dlog C (a*b) ∈ N
        by_cases h : a = 0
        · simp [h]
        by_cases h' : b = 0
        · simp [h']
        rw [dlog_mul _ h h']
        exact N.add_mem ha hb }
  obtain ⟨u,hu⟩ := hv.symm
  have hz' (i : I) : dlog C (algebraMap R F (z i)) ∈ N :=
    Submodule.subset_span ⟨Sum.inl i,rfl⟩
  have ht' (j : J) : KaehlerDifferential.D C F (algebraMap k F (t j)) ∈ N :=
    Submodule.subset_span ⟨Sum.inr j,rfl⟩
  rw [← hu,map_mul,map_prod]
  apply P.mul_mem
  · refine P.prod_mem fun i _ => ?_
    rw [map_pow]
    exact P.pow_mem (hz' i) _
  · change (algebraMap R F (u : R))⁻¹ • KaehlerDifferential.D C F (algebraMap R F ↑u) ∈ N
    have e : (algebraMap R F (u : R))⁻¹ = algebraMap R F (↑u⁻¹ : R) := by
      rw [inv_eq_of_mul_eq_one_right (by rw [← map_mul,Units.mul_inv,map_one])]
    rw [e,IsScalarTower.algebraMap_smul]
    exact N.smul_mem _ (regular hz ht N hz' ht' _)

end Local

section Matrix
variable {R F V I : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup V]
  [Module R V] [Module F V] [IsScalarTower R F V] [Fintype I] [DecidableEq I]

private lemma det_multiple (B : Basis I F V) (v w : I → V)
    (h : ∀ i, v i ∈ Submodule.span R (Set.range w)) :
    ∃ u : R, B.det v = B.det w * algebraMap R F u := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (h i)
  let M : Matrix I I R := Matrix.of fun i j => a j i
  have e : B.toMatrix v = B.toMatrix w * (algebraMap R F).mapMatrix M := by
    ext i j
    rw [Basis.toMatrix_apply,← ha j,Matrix.mul_apply,map_sum,Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (B.repr (a j k • w k)) i = (B.repr (w k)) i * algebraMap R F (a j k)
    rw [← IsScalarTower.algebraMap_smul F, map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  exact ⟨M.det,by rw [Basis.det_apply,e,Matrix.det_mul,RingHom.map_det,Basis.det_apply]⟩

end Matrix

section Jacobian
open Marked Set

variable {H k F I J : Type} [Field H] [Field k] [Field F] [CharZero H] [CharZero k]
  [CharZero F] [Algebra H F] [Algebra k F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A single nonzero scalar compares the dlog Jacobians at every local
ring, even when the relative dimension drops after adjoining constants.
Here I indexes coordinates on the target and J on the source. -/
theorem jacobian
    (h : Algebra.IsAlgebraic (Algebra.adjoin H (range (algebraMap k F))) F)
    {x : I → H} (hx : IsTranscendenceBasis ℚ x)
    {w : J → F} (hw : IsTranscendenceBasis k w) :
    ∃ d : F, d ≠ 0 ∧ ∀ (R : Type) [CommRing R] [Algebra k R] [Algebra R F]
      [IsScalarTower k R F] (z : J → R) (_ : (algebraMap k R).FormalChart z)
      (y : I → H) (v : I → R) (_ : ∀ i, algebraMap H F (y i) = algebraMap R F (v i))
      (_ : ∀ i, ∃ n : J → ℕ, Associated (v i) (∏ j, z j ^ n j)),
      ∃ u : R, algebraMap H F (relative hx y) =
        d * relative hw (algebraMap R F ∘ z) * algebraMap R F u := by
  classical
  obtain ⟨C,hx'⟩ := coefficient_basis h hx
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis C k
  let A := kaehlerBasis (ht.sumElim_comp hw)
  let B := kaehlerBasis hx'
  let e := A.indexEquiv B
  have : Finite (J ⊕ t) := Finite.of_injective e e.injective
  have : Finite t := Finite.of_injective (Sum.inr : t → J ⊕ t) Sum.inr_injective
  let : Fintype t := Fintype.ofFinite _
  let B' := B.reindex e.symm
  refine ⟨B'.det A,(B'.isUnit_det A).ne_zero,?_⟩
  intro R _ _ _ _ z hz y v hy hv
  let u := Sum.elim (fun i => dlog C (algebraMap R F (z i)))
    (fun j : t => KaehlerDifferential.D C F (algebraMap k F j))
  let l := (fun i => dlog C (algebraMap H F (y i))) ∘ e
  have hi (i) : l i ∈ Submodule.span R (Set.range u) := by
    dsimp only [l,Function.comp_apply]
    rw [hy]
    obtain ⟨n,hn⟩ := hv (e i)
    exact monomial_mem hz ht hn
  obtain ⟨r,hr⟩ := det_multiple (R := R) A l u hi
  refine ⟨r,?_⟩
  have he : algebraMap H F (relative hx y) = B'.det l := by
    rw [← Charts.relative_square hx hx',show B' = B.reindex e.symm from rfl,
      Basis.det_reindex]
    unfold l
    rw [Function.comp_assoc, e.self_comp_symm,Function.comp_id]
    rfl
  have hu : A.det u = relative hw (algebraMap R F ∘ z) := mixed_det hw ht _
  rw [he]
  conv_lhs => rw [B'.det.eq_smul_basis_det A,AlternatingMap.smul_apply,smul_eq_mul,hr,hu]
  rw [mul_assoc]

end Jacobian

section Geometric

open CategoryTheory AlgebraicGeometry Marked
open Prelog LogSch

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {k : Type} [Field k]
  {π : X ⟶ Sp k} {ρ : Y ⟶ Sp ℚ} {D : Set X} {E : Set Y}
  (p : X ⟶ Y) [IsDominant p]

omit [IsIntegral X] [IsIntegral Y] [IsDominant p] in
private lemma pull_monomial (s : Set.MapsTo p Dᶜ Eᶜ) (h : SNC π D) (g : SNC ρ E)
    {a b : ℕ} {x : X} {z : Fin b → X.Os x} {y : Fin a → Y.Os (p x)}
    (hz : IsLogChart π D x z) (hy : IsLogChart ρ E (p x) y) (i : Fin a) :
    ∃ n : Fin b → ℕ, Associated (p.mapOs x (y i)) (∏ j, z j ^ n j) := by
  let φ : (boundaryStalk E (p x)).Hom (boundaryStalk D x) (p.mapOs x) :=
    (divisorialMap p s).log.stalk x
  obtain ⟨m,_,he⟩ := hy.freeGenerators g.nc
  rw [← he i,← φ.comm (m i)]
  exact (hz.freeGenerators h.nc).monomial ((divisorial X Dᶜ).isLog x) (φ.map (m i))

/-- Generically finite onto the image after adjoining k. -/
def FiniteImage (π : X ⟶ Sp k) : Prop :=
  letI := π.spFn.toAlgebra
  Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range p.mapFn)) X.Fn

private lemma finiteImage_symm (h : FiniteImage p π) :
    letI := p.mapFn.toAlgebra
    Algebra.IsAlgebraic (Algebra.adjoin Y.Fn (Set.range π.spFn)) X.Fn := by
  let := π.spFn.toAlgebra
  let := p.mapFn.toAlgebra
  have he : (Algebra.adjoin Y.Fn (Set.range π.spFn)).toSubring =
      (Algebra.adjoin k (Set.range p.mapFn)).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure,Algebra.adjoin_eq_ring_closure,Set.union_comm]
    rfl
  change Algebra.IsAlgebraic (Algebra.adjoin Y.Fn (Set.range π.spFn)).toSubring X.Fn
  rw [he]
  exact (IntermediateField.isAlgebraic_adjoin_iff_top (F := k) (s := Set.range p.mapFn)).mp h

variable [CharZero k]

omit [CharZero k] in
private lemma generators [CharZero X.Fn] (h : SNC π D) :
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (w : Fin n → X.Fn) (hw : IsTranscendenceBasis k w) (c : X.Fn),
      c ≠ 0 ∧ ∀ x : X, ∃ (z : Fin n → X.Os x) (u : X.Rawˣ), IsLogChart π D x z ∧
        (logCanonical π D).RegAt x u.val ∧ X.atGen u.val = c * relative hw (X.toFn x ∘ z) := by
  let := π.spFn.toAlgebra
  obtain ⟨n,B,t,hn,ht,hdet⟩ := chartGeneratorThm h
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis k X.Fn
  have hw := hS.comp_equiv (B.indexEquiv (kaehlerBasis hS))
  refine ⟨n,_,hw,_,mul_ne_zero ht (B.isUnit_det (kaehlerBasis hw)).ne_zero,fun x => ?_⟩
  obtain ⟨z,hz⟩ := h.exists_logChart x (hn x)
  obtain ⟨u,hu,he⟩ := hdet x z hz
  refine ⟨z,u,hz,hu,?_⟩
  conv_lhs => rw [he,B.det.eq_smul_basis_det (kaehlerBasis hw),AlternatingMap.smul_apply,smul_eq_mul]
  exact (mul_assoc ..).symm

open LineBundle

private lemma regular_ratio {x : X} {L : X.Line} {M : Y.Line}
    {u : X.Raw} {v : Y.Rawˣ} (hu : L.RegAt x u) (hv : M.RegAt (p x) v.val)
    (f : X.Fn) (r : X.Os x)
    (e : f * p.mapFn (Y.atGen v.val) = X.atGen u * X.toFn x r) :
    (L / p.lineMap M).Regular x f := by
  have hu' := hu.regular.mul (regular_one.mpr (X.toFn_mem x r))
  rw [mul_one] at hu'
  have hv' := Regular.pull p (hv.regular_inv (Pi.isUnit_iff.mp v.isUnit _))
  rw [map_inv,map_inv₀] at hv'
  have hn := (map_ne_zero_iff p.mapFn p.mapFn.injective).mpr (Y.atGen_unit_ne_zero v)
  rw [div_eq_mul_inv,← mul_inv_cancel_right₀ hn f,e]
  exact hu'.mul hv'

/-- Formula (5.1). This is a genuine nonzero regular section on X.
There is no equality-of-dimensions hypothesis, no assumption of
finiteness on the constants and no choice of local coordinates in the input. -/
theorem dcoeff (h : SNC π D) (g : SNC ρ E) (s : Set.MapsTo p Dᶜ Eᶜ) (hf : FiniteImage p π) :
    ∃ σ : X.Raw, (logCanonical π D / p.lineMap (logCanonical ρ E)).Reg σ ∧ X.atGen σ ≠ 0 := by
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have : CharZero Y.Fn := charZero_of_injective_ringHom ρ.spFn.injective
  let := π.spFn.toAlgebra
  let := p.mapFn.toAlgebra
  have gy := generators g
  rw [show ρ.spFn.toAlgebra = (inferInstance : Algebra ℚ Y.Fn) from Subsingleton.elim ..] at gy
  obtain ⟨a,x,hx,c,hc,hy⟩ := gy
  obtain ⟨b,w,hw,f,hf',hz⟩ := generators h
  obtain ⟨d,hd,hd'⟩ := jacobian (H := Y.Fn) (k := k) (F := X.Fn)
    (finiteImage_symm p hf) hx hw
  have hn := (map_ne_zero_iff p.mapFn p.mapFn.injective).mpr hc
  let j := f / (p.mapFn c * d)
  have hj : ∀ l, (logCanonical π D / p.lineMap (logCanonical ρ E)).Regular l j := by
    intro l
    let := (π.spOs l).toAlgebra
    have tower : IsScalarTower k (X.Os l) X.Fn :=
      .of_algebraMap_eq fun r => (π.toFn_spOs l r).symm
    obtain ⟨z,u,ht,hu,eu⟩ := hz l
    obtain ⟨y,v,ht',hv,ev⟩ := hy (p l)
    have hz' := (Sp.chart_iff.mp ht.chart).2
    rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at hz'
    obtain ⟨r,hr⟩ := @hd' (X.Os l) _ _ _ tower z hz' (Y.toFn _ ∘ y) (p.mapOs l ∘ y)
      (fun i => p.mapFn_toFn l (y i)) (pull_monomial p s h g ht ht')
    refine regular_ratio p hu hv j r ?_
    change p.mapFn (relative hx (Y.toFn _ ∘ y)) =
      d * relative hw (X.toFn _ ∘ z) * X.toFn l r at hr
    rw [ev,eu,map_mul,hr]
    unfold j
    rw [div_mul_eq_mul_div,div_eq_iff (mul_ne_zero hn hd)]
    ac_rfl
  obtain ⟨σ,hσ,hj⟩ := regular_everywhere_iff.mp hj
  exact ⟨σ,hσ,hj.trans_ne (div_ne_zero hf' (mul_ne_zero hn hd))⟩

open Filter Topology Adelic Sequences Global Intrinsic SmallField

variable [IsProjective π] [IsProjective ρ]
  {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)

/-- The height comparison and equality of reduced counts on any model
of the closure over the small field with SNC inverse boundary. -/
theorem comparison {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (z : X.pt (L F hh)) (hz : z.support = genericPoint X)
    (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)
    (h : SNC π D) (g : SNC ρ E) (s : D = p ⁻¹' E) (hf : FiniteImage p π) :
    lineHeight (p.pt z) (constants hh ρ _) (logCanonical ρ E) ≤
      lineHeight z hm (logCanonical π D) ∧ reduced z D = reduced (p.pt z) E := by
  subst D
  obtain ⟨σ,hσ,hn⟩ := dcoeff p h g (fun _ he => he) hf
  have hi : IsUnit (σ z.support) := by
    rw [hz]
    exact isUnit_iff_ne_zero.mpr hn
  have he := section_nonneg z hm hσ hi
  rw [div_eq_mul_inv,Intrinsic.add,Intrinsic.inv,pull z hm p (constants hh ρ _),
    ← sub_eq_add_neg] at he
  refine ⟨sub_nonneg.mp he,closed_pullback z hm p (constants hh ρ _) g.isClosed ?_⟩
  rw [Scheme.pt.support_pt,hz]
  exact (show genericPoint X ∉ p ⁻¹' E from ArithmeticJacobian.Bridge.generic_avoid h.isClosed
    (Set.nonempty_compl.mp h.dense_compl.nonempty))

/-- §5 with the rank drop handled by differentiating the coefficients. -/
theorem rational (z : X.pt (L (Adelic.Rational ι) hh)) (hz : z.support = genericPoint X)
    (hm : ∀ r, ((π.pt z).toRingHom r).val ∈ small hh)
    (h : SNC π D) (g : SNC ρ E) (s : D = p ⁻¹' E) (hf : FiniteImage p π) :
    lineHeight (p.pt z) (constants hh ρ _) (logCanonical ρ E) ≤ reduced (p.pt z) E := by
  obtain ⟨hl,he⟩ := comparison p hh z hz hm h g s hf
  exact (hl.trans (logarithmic hh z hz hm h)).trans_eq he

end Geometric

end VojtaGVF.Coefficients
