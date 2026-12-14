module
public import VojtaGVF.Tangent
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.JacobianScalar
public import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology Module Function CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.LogFibre
variable {F K I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J] {l : ℕ}

lemma peak_eq_max {r : I → F} (hr : r ≠ 0) (w : Place F) : peak w r = w.abvMax r := by
  have : Nonempty I := (Function.ne_iff.mp hr).nonempty
  refine le_antisymm (peak_le (w.abvMax_nonneg r) (w.le_abvMax (Set.finite_range _))) ?_
  obtain ⟨i,hi⟩ := w.exists_eq_abvMax (Set.finite_range r)
  exact hi ▸ le_peak w r i

lemma peak_ne {r : I → F} (hr : r ≠ 0) (w : Place F) : peak w r ≠ 0 := by
  rw [peak_eq_max hr]
  exact (w.abvMax_pos (Set.finite_range _) hr).ne'

/-- Norm of an alternating form via a finite family of evaluations,
using the same twisting frame as for the tangent norm. -/
def wedgeNorm (l : ℕ) (a : J → F) (r : I → F) (w : Place F) := peak w r / peak w a ^ l

lemma log_wedge {r : I → F} {a : J → F} (ha : a ≠ 0) (hr : r ≠ 0) (w : Place F) :
    Real.log (wedgeNorm l a r w) = Real.log (w.abvMax r) - l * Real.log (w.abvMax a) := by
  rw [wedgeNorm,Real.log_div (peak_ne hr _) (pow_ne_zero _ (peak_ne ha _)),Real.log_pow,
    peak_eq_max ha,peak_eq_max hr]

lemma finite_wedge {r : I → F} {a : J → F} (ha : a ≠ 0) (hr : r ≠ 0) :
    HasFiniteSupport fun w : Place F => Real.log (wedgeNorm l a r w) := by
  simp only [log_wedge ha hr]
  exact (Place.hasFiniteSupport_log_abvMax (Set.finite_range r)).sub
    ((Place.hasFiniteSupport_log_abvMax (Set.finite_range a)).mul_right (fun _ => (l : ℝ)))

theorem sum_wedge (l : ℕ) {r : I → F} {a : J → F} (ha : a ≠ 0) (hr : r ≠ 0) :
    (∑ᶠ w : Place F, w.weight * Real.log (wedgeNorm l a r w)) =
      projectiveHeight r - l * projectiveHeight a := by
  have hf {ι : Type} [Fintype ι] (s : ι → F) : HasFiniteSupport
      (fun w : Place F => w.weight * Real.log (w.abvMax s)) :=
    (Place.hasFiniteSupport_log_abvMax (Set.finite_range s)).mul_right _
  have hfa : HasFiniteSupport (fun w : Place F => (l : ℝ) * (w.weight * Real.log (w.abvMax a))) :=
    (hf a).mul_right _
  simp only [log_wedge ha hr,mul_sub, mul_left_comm _ (l : ℝ),
    finsum_sub_distrib (hf r) hfa,← mul_finsum,projectiveHeight_eq (Set.finite_range _),
    Place.logHeight_eq _ (Set.finite_range _)]
  rfl

section Height

variable [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {P M : X.Line} {a : J → X.Raw} {r : I → X.Raw}

omit [IsIntegral X] [NumberField F] [Fintype J] in
lemma generators_ne (ha : P.Generates a) (x : X.pt F) : (fun j => x.eval (a j)) ≠ 0 := by
  obtain ⟨i,hi⟩ := ha.exists_isUnit x.support
  exact Function.ne_iff.mpr ⟨i,(hi.map x.evalOs).ne_zero⟩

include π in
/-- The minus sign in §7. The generators in the numerator are
sections of P^l ⊗ Mᵛ. The error is independent of the point, the
field degree and the chosen nonzero scalar in the fibre of M. -/
theorem height_wedge {h : X → ℝ} (hm : IsWeil M h) (ha : P.Generates a)
    (hr : (P ^ l / M).Generates r) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (q : F), q ≠ 0 →
      |h x.support - (-(∑ᶠ w : Place F, w.weight *
        Real.log (wedgeNorm l (fun j => x.eval (a j)) (fun i => q * x.eval (r i)) w)))| ≤ C := by
  obtain ⟨g,hg⟩ := heightSpec.exists_height π P
  obtain ⟨A,hA⟩ := hg.projective heightSpec.toCenterSpec π ha
  obtain ⟨B,hB⟩ := ((hg.pow l).div hm).projective heightSpec.toCenterSpec π hr
  refine ⟨B + l * A,?_⟩
  intro F _ _ x q hq
  have hn : (fun i => q * x.eval (r i)) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (generators_ne hr x)
    exact Function.ne_iff.mpr ⟨i,mul_ne_zero hq hi⟩
  rw [sum_wedge l (generators_ne ha x) hn,projectiveHeight_mul (Set.finite_range _) hq]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp (hA x)
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp (hB x)
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  exact abs_le.mpr ⟨by linarith only [hb₂,mul_le_mul_of_nonneg_left ha₁ hl],
    by linarith only [hb₁,mul_le_mul_of_nonneg_left ha₂ hl]⟩

end Height

section Plucker

variable {X : Scheme.{0}} {P : X.Line} {W : ModSh.{0,0,0} X.𝒪}
  (h : W.VBOfRank l) (t : I → W.Hom P.toMod)

def forms (x : X) : I → Dual (X.Os x) (W x) := fun i => t i x

/-- Plücker sections for a rank-l subbundle, in the determinant
trivializations provided by the exterior power. -/
def minors (s : Fin l → I) : X.Raw := fun x =>
  Wedge.lift (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun i => forms t x (s i))) ((h.detLinearEquiv x).symm 1)

omit [Fintype I] in
lemma minor_eval (x : X) (b : Fin l → W x) (s : Fin l → I) :
    h.volume x b * minors h t s x = (Matrix.of fun i j => forms t x (s i) (b j)).det := by
  let g := Wedge.lift (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun i => forms t x (s i)))
  change h.volume x b • g ((h.detLinearEquiv x).symm 1) = _
  rw [← map_smul,← map_smul,smul_eq_mul,mul_one]
  change g ((h.detLinearEquiv x).symm ((h.detLinearEquiv x) (Wedge.wedge _ l b))) = _
  rw [LinearEquiv.symm_apply_apply,show g = _ from rfl,Wedge.lift_wedge,← Matrix.det_transpose]
  rfl

private lemma det_regular {x : X} (u : Fin l → Fin l → X.Raw)
    (hu : ∀ i j, P.RegAt x (u i j)) :
    (P^l).RegAt x (fun y => (Matrix.of fun i j => u i j y).det) := by
  let g (σ : Equiv.Perm (Fin l)) : X.Raw := ∏ i, u (σ i) i
  have hg (σ) : (P^l).RegAt x (g σ) := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      LineBundle.regAt_prod (N := fun _ => P) (I := Finset.univ)
        (f := fun i => u (σ i) i) (fun i _ => hu _ _)
  have he : (fun y => (Matrix.of fun i j => u i j y).det) =
      ∑ σ, ((Equiv.Perm.sign σ : ℤ) : X.Raw) * g σ := by
    funext y
    simp [Matrix.det_apply', Finset.sum_apply, g, Finset.prod_apply]
  rw [he]
  apply LineBundle.regAt_sum
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · simpa [he] using hg σ
  · simpa [he] using (hg σ).neg

omit [Fintype I] in
theorem minors_regular (s : Fin l → I) : (P^l / W.detLine).Reg (minors h t s) := by
  intro x
  obtain ⟨b,hb,he⟩ := ModSh.freeAt_iff_basis.mp (h x)
  obtain ⟨e,he⟩ := he.self_of_nhds
  let d : X.Raw := fun y => h.volume y (fun j => b j y)
  have hd : W.detLine.RegAt x d := h.regAt_volume hb
  have hu : IsUnit (d x) := (h.isUnit_volume_iff _).mpr ⟨e,funext he⟩
  apply (hd.smul_twist_iff (M := (P^l / W.detLine).toMod) hu).mp
  change (W.detLine * (P^l / W.detLine)).RegAt x (d * minors h t s)
  rw [mul_div_cancel]
  have ha := det_regular (P := P) (fun i j => (t (s i)).rawMap (b j)) (x := x)
    (fun i j => (t (s i)).regAt (hb j))
  exact ha.congr (Eventually.of_forall fun y => (minor_eval h t y (fun j => b j y) s).symm)

private theorem unitMinor {R V : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup V] [Module R V] (b : Basis (Fin l) R V) (f : I → Dual R V)
    (hf : Submodule.span R (Set.range f) = ⊤) :
    ∃ s : Fin l → I, IsUnit (Matrix.of fun i j => f (s i) (b j)).det := by
  classical
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun R (v := f)
    (x := b.coord i)).mp (by rw [hf]; exact Submodule.mem_top)
  let d : MultilinearMap R (fun _ : Fin l => Dual R V) R :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap
      (fun _ => LinearMap.pi fun j => LinearMap.applyₗ (b j))
  have eq : d b.coord = 1 := by
    change (Matrix.of fun i j => b.coord i (b j)).det = _
    rw [show (Matrix.of fun i j => b.coord i (b j)) = 1 by
      ext i j; simp [Basis.coord_apply, Finsupp.single_apply, Matrix.one_apply, eq_comm],
      Matrix.det_one]
  rw [← show (fun i => ∑ j, a i j • f j) = b.coord from funext ha,
    d.map_sum (fun i j => a i j • f j)] at eq
  by_contra! h
  have hu : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← eq]
    apply Ideal.sum_mem
    intro s _
    rw [d.map_smul_univ (fun i => a i (s i)) (fun i => f (s i)),smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (h s)
  exact (show ¬IsUnit (1 : R) from hu) isUnit_one

include h in
/-- Restrict the generating sections of the twisted dual to the
rank-l bundle W. Their minors generate P^l / det W everywhere. -/
theorem minors_generate (ht : ∀ x, Submodule.span (X.Os x) (Set.range (forms t x)) = ⊤) :
    (P^l / W.detLine).Generates (minors h t) := by
  refine ⟨minors_regular h t,fun x => ?_⟩
  obtain ⟨b⟩ := h.exists_os_basis x
  obtain ⟨s,hs⟩ := unitMinor b (forms t x) (ht x)
  rw [← minor_eval h t x b s] at hs
  exact ⟨s,(IsUnit.mul_iff.mp hs).2⟩

end Plucker

section Fibre
open scoped Matrix

variable {X : Scheme.{0}} {P : X.Line} {W : ModSh.{0,0,0} X.𝒪}
  (h : W.VBOfRank l) (t : I → W.Hom P.toMod)

/-- The restriction of one twisted form to the fibre, using the
stalk frame of P. -/
def formAt (x : X.pt F) (i : I) : DualFibre W x where
  toFun u := x.evalOs (forms t x.support i u)
  map_add' := by intros; rw [map_add,map_add]
  map_smul' := by intros; rw [map_smul,smul_eq_mul,map_mul]; rfl

include h in
omit [Fintype I] [NumberField F] in
lemma plucker_eval (x : X.pt F) (q : DualFibre W x [⋀^Fin l]→ₗ[F] F) (hq : q ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ s : Fin l → I,
      q (formAt t x ∘ s) = c * x.eval (minors h t s) := by
  obtain ⟨b⟩ := h.exists_os_basis x.support
  let e : Basis (Fin l) F (DualFibre W x) :=
    (Pi.basisFun F _).map (coordinates x.evalOs b).symm
  have hn : q e ≠ 0 := by
    intro he
    exact hq ((AlternatingMap.eq_smul_basis_det e q).trans (by rw [he,zero_smul]))
  refine ⟨q e * x.evalOs (h.volume x.support b),
    mul_ne_zero hn ((h.isUnit_volume_basis b).map x.evalOs).ne_zero,fun s => ?_⟩
  have he : e.toMatrix (formAt t x ∘ s) =
      x.evalOs.mapMatrix (Matrix.of fun i j => forms t x.support (s i) (b j))ᵀ := by
    ext i j
    rw [Basis.toMatrix_apply,show e = _ from rfl,Basis.map_repr,LinearEquiv.trans_apply,
      Pi.basisFun_repr]
    rfl
  have hd : q (formAt t x ∘ s) = q e * e.det (formAt t x ∘ s) :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e q) _
  rw [hd,Basis.det_apply,he,← RingHom.map_det,Matrix.det_transpose,
    ← minor_eval h t x.support b s,map_mul,mul_assoc]
  rfl

variable [Field K] [NumberField K] [IsIntegral X] (π : X ⟶ Sp K) [IsProper π]

include h π in
/-- Formula (7.4) for a rank-l bundle W, in particular for the
tautological subbundle on a Grassmannian. The t_i are the restrictions
of the twisted dual generators. The vector q belongs to det(W_x),
realized as an alternating form on (W_x)ᵛ. -/
theorem determinant_height {g : X → ℝ} (hg : IsWeil W.detLine g)
    {a : J → X.Raw} (ha : P.Generates a)
    (ht : ∀ x, Submodule.span (X.Os x) (Set.range (forms t x)) = ⊤) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F)
      (q : DualFibre W x [⋀^Fin l]→ₗ[F] F), q ≠ 0 →
      |g x.support - (-(∑ᶠ w : Place F, w.weight * Real.log
        (wedgeNorm l (x.eval ∘ a) (fun s => q (formAt t x ∘ s)) w)))| ≤ C := by
  obtain ⟨C,hC⟩ := height_wedge π hg ha (minors_generate h t ht)
  refine ⟨C,?_⟩
  intro F _ _ x q hq
  obtain ⟨c,hc,he⟩ := plucker_eval h t x q hq
  simp_rw [he]
  exact hC x c hc

end Fibre
end VojtaGVF.LogFibre
