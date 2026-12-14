module

public import VojtaGVF.Slope
public import VojtaGVF.Constants
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basis

@[expose] public section
noncomputable section
open Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace VojtaGVF.Cotangent

section ResidueRows
variable {n r : ℕ} {R : Type} [CommRing R]

/-- At a generic branch P, after clearing a common denominator outside P,
the Plücker coordinates come from rows whose logarithmic residues at P
all vanish. Only columns through this branch are constrained. -/
def ZeroResidue (z : Fin n → R) (s : Finset (Fin r ↪ Fin n))
    (c : (Fin r ↪ Fin n) → R) (P : Ideal R) : Prop :=
  ∃ (t : R) (m : Matrix (Fin r) (Fin n) R), t ∉ P ∧
    (∀ i, z i ∈ P → ∀ j, m j i ∈ P) ∧
    ∀ a ∈ s, t * c a = (m.submatrix id a).det

lemma ZeroResidue.vanish {z : Fin n → R} {s : Finset (Fin r ↪ Fin n)}
    {c : (Fin r ↪ Fin n) → R} {P : Ideal R} (h : ZeroResidue z s c P)
    (hp : P.IsPrime) {a : Fin r ↪ Fin n} (ha : a ∈ s)
    {i : Fin r} (hi : z (a i) ∈ P) : c a ∈ P := by
  obtain ⟨t,m,ht,hm,hc⟩ := h
  apply Or.resolve_left (hp.mem_or_mem (x := t) ?_) ht
  rw [hc _ ha,← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  exact Matrix.det_eq_zero_of_column_eq_zero i fun j =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hm _ hi j)

variable {X : Scheme.{0}} {π : X ⟶ Sp ℚ} {B : Set X} {y : X} {z : Fin n → X.Os y}

lemma radical_stalk (B : Set X) (y : X) :
    ((boundaryIdeal B).stalk y).radical = (boundaryIdeal B).stalk y := by
  rw [← stalk_radical,← vanishingIdeal_support]
  unfold boundaryIdeal
  rw [SetLike.coe_injective (coe_support_vanishingIdeal _)]

open scoped nonZeroDivisors in
/-- Reducedness converts the tests at minimal primes into simultaneous
divisibility by all selected local equations, with no factorial or
multiplicity loss. -/
lemma remove_factors (hz : IsLogChart π B y z) {t : Finset (Fin n)}
    {c : X.Os y} (h : ∀ P ∈ ((boundaryIdeal B).stalk y).minimalPrimes,
      ∀ i ∈ t, z i ∈ P → c ∈ P) : (∏ i ∈ t, z i) ∣ c := by
  let b := ∏ i ∈ Finset.univ \ t, z i
  have hb : b ∈ (X.Os y)⁰ := prod_mem fun i _ => hz.regular i
  have he : b * (∏ i ∈ t, z i) = ∏ i, z i :=
    Finset.prod_sdiff (Finset.subset_univ t)
  have hv : b * c ∈ (boundaryIdeal B).stalk y := by
    rw [← radical_stalk B y, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro P hp
    have : P.IsPrime := hp.1.1
    have hd : b * (∏ i ∈ t, z i) ∈ P := by
      apply hp.1.2
      rw [he,hz.eqn]
      exact Ideal.mem_span_singleton_self _
    rcases this.mem_or_mem hd with h₁|h₁
    · exact P.mul_mem_right _ h₁
    obtain ⟨i,hi,hi'⟩ := Ideal.IsPrime.prod_mem_iff.mp h₁
    exact P.mul_mem_left _ (h P hp i hi hi')
  rw [hz.eqn,← he,Ideal.mem_span_singleton] at hv
  obtain ⟨q,hq⟩ := hv
  rw [mul_assoc] at hq
  exact ⟨q,(mul_cancel_left_mem_nonZeroDivisors hb).mp hq⟩

lemma remove_poles (hz : IsLogChart π B y z)
    {s : Finset (Fin r ↪ Fin n)} {c : (Fin r ↪ Fin n) → X.Os y}
    (h : ∀ P ∈ ((boundaryIdeal B).stalk y).minimalPrimes, ZeroResidue z s c P)
    {a : Fin r ↪ Fin n} (ha : a ∈ s) : (∏ j, z (a j)) ∣ c a := by
  rw [← Finset.prod_image a.injective.injOn]
  apply remove_factors hz
  intro P hp i hi hi'
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact (h P hp).vanish hp.1.1 ha hi'

end ResidueRows

section RegularWedge
variable {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn] {π : X ⟶ Sp ℚ}
  {y : X} {n r : ℕ} {z : Fin n → X.Os y} {B D : Set X}
  {T : X.Line} {w : Fin r → Ω[X.Fn⁄ℚ]}

lemma shift (x : X.Os y) : ∃ u t : X.Os y, IsUnit u ∧
    KaehlerDifferential.D ℚ X.Fn (X.toFn y x) = X.toFn y t • dlog ℚ (X.toFn y u) := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with h|h
  · exact ⟨x,x,h,(self_smul_dlog _ _).symm⟩
  · refine ⟨1-x,-(1-x),h,?_⟩
    rw [map_neg,neg_smul,self_smul_dlog,map_sub,map_one,map_sub,
      Derivation.map_one_eq_zero,zero_sub,neg_neg]

abbrev lattice (D : Set X) (y : X) (r : ℕ) :=
  Submodule.span (X.fnLocal y) (generators D y r)

lemma scale {m : Form X.Fn r} (c : X.Os y) (h : m ∈ lattice D y r) :
    X.toFn y c • m ∈ lattice D y r :=
  Submodule.smul_mem _ (⟨_,X.toFn_mem y c⟩ : X.fnLocal y) h

def logWedge (x : Fin r → X.Os y) :=
  Wedge.wedge X.Fn r (fun i => dlog ℚ (X.toFn y (x i)))

lemma cancel_poles (D : Set X) {x : Fin r → X.Os y} {c : X.Os y}
    (h : (∏ i, x i) ∣ c) : X.toFn y c • logWedge x ∈ lattice D y r := by
  obtain ⟨q,hq⟩ := h
  rw [hq,mul_comm,map_mul,mul_smul]
  apply scale
  choose u t hu ht using fun i => shift (x i)
  have he : (fun i => X.toFn y (x i) • dlog ℚ (X.toFn y (x i))) =
      (fun i => X.toFn y (t i) • dlog ℚ (X.toFn y (u i))) :=
    funext fun i => (self_smul_dlog ..).trans (ht i)
  rw [logWedge,map_prod,← AlternatingMap.map_smul_univ,he,
    AlternatingMap.map_smul_univ,← map_prod]
  refine scale _ (Submodule.subset_span ⟨X.toFn y ∘ u,fun i => ?_,rfl⟩)
  exact ⟨((hu i).map _).ne_zero,X.toFn_mem ..,fun _ => X.toFn_inv_mem (hu i)⟩

/-- Local expression of the determinant line in an SNC chart. At each
generic branch outside D the minors have a common row presentation
with zero residue. No choice of lifts of the residue field is needed. -/
def Residues (π : X ⟶ Sp ℚ) (B D : Set X) (T : X.Line) (w : Fin r → Ω[X.Fn⁄ℚ]) : Prop :=
  ∀ y : X, ∃ (n : ℕ) (z : Fin n → X.Os y) (s : Finset (Fin r ↪ Fin n))
    (c : (Fin r ↪ Fin n) → X.Os y), IsLogChart π B y z ∧
    (T.coeff y)⁻¹ • Wedge.wedge X.Fn r w =
      ∑ a ∈ s, X.toFn y (c a) • logWedge (z ∘ a) ∧
    (y ∉ D → ∀ P ∈ ((boundaryIdeal B).stalk y).minimalPrimes, ZeroResidue z s c P)

theorem Residues.regular (h : Residues π B D T w) : LogSection T D w := by
  intro y
  obtain ⟨n,z,s,c,hz,he,hc⟩ := h y
  rw [he]
  refine Submodule.sum_mem _ fun a ha => ?_
  by_cases hy : y ∈ D
  · refine scale _ (Submodule.subset_span ⟨X.toFn y ∘ z ∘ a,fun i => ?_,rfl⟩)
    exact ⟨hz.toFn_ne_zero _,X.toFn_mem ..,fun hn => (hn hy).elim⟩
  · exact cancel_poles D (x := z ∘ a) (remove_poles hz (hc hy) ha)

end RegularWedge

section Reflexive
variable {K : Type} [Field K] {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module K V]
  {M : Type} [AddCommGroup M] [Module R M] {σ : R →+* K} {n r : ℕ} {f : M →ₛₗ[σ] V}

/-- The generic image of the *actual* double dual of the exterior power.
The equality in the generic fibre is expressed by clearing one denominator:
the same nonzero a clears both the element of the bidual and its image. -/
def InDet (f : M →ₛₗ[σ] V) (t : Wedge K r V) : Prop :=
  ∃ (q : Dual R (Dual R (Wedge R r M))) (a : R) (x : Wedge R r M),
    σ a ≠ 0 ∧ a • q = Dual.eval R _ x ∧ σ a • t = Wedge.mapₛₗ r f x

lemma inDet_image (x : Wedge R r M) : InDet f (Wedge.mapₛₗ r f x) :=
  ⟨Dual.eval R _ x, 1, x, by simp, one_smul _ _, by simp⟩

lemma InDet.map {W : Type} [AddCommGroup W] [Module K W]
    {t : Wedge K r V} (ht : InDet f t) (l : V →ₗ[K] W) :
    InDet (l.comp f) (Wedge.map r l t) := by
  obtain ⟨q,a,x,ha,hq,hx⟩ := ht
  refine ⟨q,a,x,ha,hq,?_⟩
  have he : (Wedge.map r l).comp (Wedge.mapₛₗ r f) = Wedge.mapₛₗ r (l.comp f) := by
    apply Wedge.ext
    intro y
    rw [LinearMap.comp_apply,Wedge.mapₛₗ_wedge,Wedge.map_wedge,Wedge.mapₛₗ_wedge]
    rfl
  rw [← map_smul,hx,← he]
  rfl

lemma InDet.integral {t : Wedge K r V} (ht : InDet f t) (hσ : Function.Injective σ)
    (l : Wedge K r V →ₗ[K] K)
    (hl : ∀ v : Fin r → M, l (Wedge.wedge K r (f ∘ v)) ∈ σ.range) : l t ∈ σ.range := by
  obtain ⟨q,a,x,ha,hq,hx⟩ := ht
  have hm (w : Wedge R r M) : l (Wedge.mapₛₗ r f w) ∈ σ.range := by
    induction w using Wedge.induction with
    | zero => rw [map_zero,map_zero]; exact σ.range.zero_mem
    | ι v => rw [Wedge.mapₛₗ_wedge]; exact hl v
    | add _ _ h k => rw [map_add,map_add]; exact σ.range.add_mem h k
    | smul c _ h =>
      rw [LinearMap.map_smulₛₗ,map_smul,smul_eq_mul]
      exact σ.range.mul_mem ⟨_,rfl⟩ h
  choose g hg using (show ∀ w, ∃ c, σ c = l (Wedge.mapₛₗ r f w) from hm)
  let b : Dual R (Wedge R r M) := {
    toFun := g
    map_add' z w := hσ (by rw [map_add,hg,hg,hg,map_add,map_add])
    map_smul' c w := hσ (by
      rw [RingHom.id_apply,smul_eq_mul,map_mul,hg,hg,LinearMap.map_smulₛₗ,map_smul,smul_eq_mul]) }
  have he : σ a * σ (q b) = l (Wedge.mapₛₗ r f x) := by
    rw [← map_mul,← smul_eq_mul,← LinearMap.smul_apply,hq,Dual.eval_apply]
    exact hg _
  rw [← hx,map_smul,smul_eq_mul] at he
  exact ⟨q b,mul_left_cancel₀ ha he⟩

lemma InDet.coord {t : Wedge K r V} (ht : InDet f t) (hσ : Function.Injective σ)
    (e : Basis (Fin n) K V) (he : ∀ x i, e.coord i (f x) ∈ σ.range)
    (s : Set.powersetCard (Fin n) r) :
    (Wedge.basis r e).coord s t ∈ σ.range := by
  apply ht.integral hσ
  intro v
  change (e.exteriorPower r).coord s (exteriorPower.ιMulti K r (f ∘ v)) ∈ σ.range
  rw [exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti]
  choose c hc using (show ∀ x i, ∃ a, σ a = e.coord i (f x) from he)
  refine ⟨Matrix.det (Matrix.of fun i j => c (v i)
    (Set.powersetCard.ofFinEmbEquiv.symm s j)),?_⟩
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => hc _ _)

end Reflexive

section ResidueStalk
variable {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn] {π : X ⟶ Sp ℚ}
  {y : X} {n r : ℕ} {z : Fin n → X.Os y} {B D : Set X}
  {T : X.Line} {w : Fin r → Ω[X.Fn⁄ℚ]}

variable {M : Type} [AddCommGroup M] [Module (X.Os y) M]

/-- Local description in logarithmic coordinates. The coefficients are
ordinary regular functions. For a point outside D their residues vanish
in the fields of the branches through the point. -/
def LogStalk (z : Fin n → X.Os y) (B D : Set X)
    (G : M →ₛₗ[X.toFn y] Ω[X.Fn⁄ℚ]) : Prop :=
  ∀ x, ∃ c : Fin n → X.Os y,
    G x = ∑ i, X.toFn y (c i) • dlog ℚ (X.toFn y (z i)) ∧
    (y ∉ D → ∀ P ∈ ((boundaryIdeal B).stalk y).minimalPrimes, ∀ i, z i ∈ P → c i ∈ P)

variable {G : M →ₛₗ[X.toFn y] Ω[X.Fn⁄ℚ]}

/-- Construct a frame whose exterior basis is logarithmic on D, regular
elsewhere. The pole removal takes place before passing to the bidual. -/
lemma LogStalk.frame (hz : IsLogChart π B y z) (hg : LogStalk z B D G) (r : ℕ) :
    ∃ e : Basis (Fin n) X.Fn Ω[X.Fn⁄ℚ], (∀ x i, e.coord i (G x) ∈ X.fnLocal y) ∧
      ∀ s, Wedge.basis r e s ∈ lattice D y r := by
  classical
  have hb := hz.dlog_basis
  rw [Subsingleton.elim π.spFn.toAlgebra (inferInstance : Algebra ℚ X.Fn)] at hb
  obtain ⟨b,hb⟩ := hb
  have he (i) : b i = dlog ℚ (X.toFn y (z i)) := hb i
  by_cases hy : y ∈ D
  · refine ⟨b,?_,?_⟩
    · intro x i
      obtain ⟨c,eq,_⟩ := hg x
      rw [eq]
      simp_rw [← he,Basis.coord_apply]
      rw [b.repr_sum_self (fun j => X.toFn y (c j))]
      exact X.toFn_mem y _
    · intro s
      let a := Set.powersetCard.ofFinEmbEquiv.symm s
      rw [Wedge.basis_apply]
      refine Submodule.subset_span ⟨X.toFn y ∘ z ∘ a,fun i => ?_,?_⟩
      · exact ⟨hz.toFn_ne_zero _,X.toFn_mem ..,fun hn => (hn hy).elim⟩
      · apply congrArg (Wedge.wedge X.Fn r)
        exact funext fun i => he _
  let e := b.isUnitSMul fun i => isUnit_iff_ne_zero.mpr (hz.toFn_ne_zero i)
  have he' (i) : e i = X.toFn y (z i) • dlog ℚ (X.toFn y (z i)) := by
    rw [show e i = _ from Basis.isUnitSMul_apply _ i,he]
  refine ⟨e,?_,?_⟩
  · intro x i
    obtain ⟨c,ex,hc⟩ := hg x
    rw [ex]
    have hd (j : Fin n) : z j ∣ c j := by
      have h := remove_factors hz (t := {j}) (c := c j)
      rw [Finset.prod_singleton] at h
      exact h fun P hp k hk => by
        rw [Finset.mem_singleton.mp hk]
        exact hc hy P hp j
    choose a ha using hd
    have eq : (∑ j, X.toFn y (c j) • dlog ℚ (X.toFn y (z j))) =
        ∑ j, (X.toFn y ∘ a) j • e j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.comp_apply,he',ha,map_mul,mul_comm,mul_smul]
    rw [eq,Basis.coord_apply,e.repr_sum_self (X.toFn y ∘ a)]
    exact X.toFn_mem y _
  · intro s
    let a := Set.powersetCard.ofFinEmbEquiv.symm s
    have h := cancel_poles D (x := z ∘ a) (dvd_refl _)
    rw [logWedge,map_prod,← AlternatingMap.map_smul_univ] at h
    rw [Wedge.basis_apply,show e ∘ a = fun i =>
        X.toFn y ((z ∘ a) i) • dlog ℚ (X.toFn y ((z ∘ a) i)) from funext fun i => he' _]
    exact h

lemma LogStalk.exterior (hz : IsLogChart π B y z) (hg : LogStalk z B D G)
    {t : Form X.Fn r} (ht : InDet G t) : t ∈ lattice D y r := by
  obtain ⟨e,he,h⟩ := hg.frame hz r
  rw [← (Wedge.basis r e).sum_repr t]
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ (⟨_, ht.coord (X.toFn_injective y) e he s⟩ : X.fnLocal y) (h s)

end ResidueStalk

end VojtaGVF.Cotangent
