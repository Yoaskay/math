module
public import VojtaGVF.Subspace
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import all OAI.NumberTheory.Vojta.Geometry.Counting.Truncation
import OAI.NumberTheory.Vojta.Geometry.Height.Center
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology Module CategoryTheory AlgebraicGeometry Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.LogFibre

variable {K F I J : Type} [Field F] [Fintype I] [Fintype J] {l : ℕ}
  {X Y : Scheme.{0}} {P : X.Line}
  {M : ModSh.{0,0,0} X.𝒪} {W : ModSh.{0,0,0} Y.𝒪}
  (f : Y ⟶ X) (φ : W.Hom (f.map𝒪.pullMod M))

namespace Subbundle

/-- Pullback of a section of Mᵛ ⊗ P, written as M → P. -/
def pull (t : M.Hom P.toMod) : ModSh.Map f.map𝒪 M (f.lineMap P).toMod where
  stalk y :=
    { toFun := fun m => f.mapOs y (t (f y) m)
      map_add' := fun u v => by rw [map_add]; exact map_add (f.mapOs y) _ _
      map_smul' := fun a m => by rw [map_smul]; exact map_mul (f.mapOs y) _ _ }
  good := Sheets.map_pull_iff.mpr fun y r hr => LineBundle.RegAt.pull f y (t.regAt hr)

def restrict (t : M.Hom P.toMod) : W.Hom (f.lineMap P).toMod :=
  (pull f t).fromPull.comp φ

variable (y : Y.pt F)

/-- Base change on tangent vectors. -/
def extend (v : DualFibre M (f.pt y)) : DualFibre (f.map𝒪.pullMod M) y :=
  (f.map𝒪.isBC_unitMod M y.support).liftₛₗ y.evalOs
    { toFun := v
      map_add' := map_add v
      map_smul' := fun a m => by
        refine (v.map_smulₛₗ a m).trans ?_
        exact congrArg (fun d : F => d • v m) (DFunLike.congr_fun (Scheme.pt.evalOs_pt f y) a) }

lemma extend_apply (v : DualFibre M (f.pt y)) (m : M (f y.support)) :
    extend f y v ((f.map𝒪.unitMod M) y.support m) = v m :=
  IsBC.liftₛₗ_apply ..

def extendMap : DualFibre M (f.pt y) →ₗ[F] DualFibre (f.map𝒪.pullMod M) y where
  toFun := extend f y
  map_add' u v := by
    refine (f.map𝒪.isBC_unitMod M y.support).ext (τ := y.evalOs) fun m => ?_
    exact (extend_apply f y (u + v) m).trans (congrArg₂ (· + ·) (extend_apply f y u m).symm
      (extend_apply f y v m).symm)
  map_smul' c v := by
    refine (f.map𝒪.isBC_unitMod M y.support).ext (τ := y.evalOs) fun m => ?_
    exact (extend_apply f y (c • v) m).trans (congrArg (fun a : F => c • a)
      (extend_apply f y v m).symm)

def project : DualFibre M (f.pt y) →ₗ[F] DualFibre W y where
  toFun v := (extendMap f y v).comp (show W y.support →ₗ[Y.Os y.support]
    (f.map𝒪.pullMod M) y.support from φ y.support)
  map_add' u v := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

omit [Fintype I] in
lemma project_form (t : I → M.Hom P.toMod) (i : I) :
    project f φ y (formAt t (f.pt y) i) = formAt (restrict f φ ∘ t) y i := by
  have he : extend f y (formAt t (f.pt y) i) = formAt (fun i => (pull f (t i)).fromPull) y i := by
    refine (f.map𝒪.isBC_unitMod M y.support).ext (τ := y.evalOs) fun m => ?_
    rw [extend_apply]
    change (f.pt y).evalOs (t i _ m) = y.evalOs ((pull f (t i)).fromPull _
      ((f.map𝒪.unitMod M) _ m))
    rw [Scheme.pt.evalOs_pt,ModSh.Map.fromPull_unitMod]
    rfl
  refine LinearMap.ext fun z => ?_
  exact DFunLike.congr_fun he (φ y.support z)

private lemma dual_span {R S A B U : Type} [CommRing R] [CommRing S]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] [Module R A] [Module S B] [Module S U]
    {n : ℕ} (b : Basis (Fin n) R A) {σ : R →+* S} (g : A →ₛₗ[σ] B) (hg : IsBC σ g)
    (t : I → Dual R A) (ht : Submodule.span R (Set.range t) = ⊤)
    (u : I → Dual S B) (he : ∀ i m, u i (g m) = σ (t i m)) (p : U →ₗ[S] B)
    (hp : ∃ r : B →ₗ[S] U, LeftInverse r p) :
    Submodule.span S (Set.range (fun i => (u i).comp p)) = ⊤ := by
  choose d hd using fun j => (Submodule.mem_span_range_iff_exists_fun R (v := t)
    (x := b.coord j)).mp (by rw [ht]; exact Submodule.mem_top)
  let e j := ∑ i, σ (d j i) • u i
  have hc (j) (m) : e j (g m) = σ (b.repr m j) := by
    simp only [e,LinearMap.sum_apply,LinearMap.smul_apply,he,smul_eq_mul,
      ← map_mul,← map_sum]
    exact congrArg σ (by simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      Basis.coord_apply] using DFunLike.congr_fun (hd j) m)
  have hs : Submodule.span S (Set.range u) = ⊤ := by
    refine top_unique (fun v _ => ?_)
    have hv : (∑ j, v (g (b j)) • e j) = v := by
      refine hg.ext (τ := RingHom.id S) fun m => ?_
      have h := congrArg (fun a => v (g a)) (b.sum_repr m)
      simp only [map_sum,LinearMap.map_smulₛₗ,map_smul,smul_eq_mul] at h
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply,hc,smul_eq_mul,mul_comm] using h
    rw [← hv]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨r,hr⟩ := hp
  have hh : Surjective p.dualMap := fun v => ⟨v.comp r,LinearMap.ext fun x => congrArg v (hr x)⟩
  change Submodule.span S (Set.range (p.dualMap ∘ u)) = ⊤
  rw [Set.range_comp,← Submodule.map_span,hs,Submodule.map_top,LinearMap.range_eq_top.mpr hh]

/-- The inclusion of a subbundle splits on each stalk. -/
def Split : Prop :=
  ∀ z : Y, ∃ r : (f.map𝒪.pullMod M) z →ₗ[Y.Os z] W z, LeftInverse r (φ z)

variable {t : I → M.Hom P.toMod} {a : J → X.Raw}

/-- Generation survives pullback and restriction. -/
lemma restrict_span {n : ℕ} (hv : M.VBOfRank n) (hp : Split f φ)
    (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤) (z : Y) :
    Submodule.span (Y.Os z) (Set.range (forms (restrict f φ ∘ t) z)) = ⊤ := by
  obtain ⟨b⟩ := hv.exists_os_basis (f z)
  refine dual_span b ((f.map𝒪.unitMod M).stalkOs z) (f.map𝒪.isBC_unitMod M z)
    _ (ht (f z)) (forms (fun i => (pull f (t i)).fromPull) z) ?_ (φ z) (hp z)
  exact fun i m => (pull f (t i)).fromPull_unitMod z m

lemma exists_plucker (h : W.VBOfRank l) :
    ∃ q : DualFibre W y [⋀^Fin l]→ₗ[F] F, q ≠ 0 := by
  obtain ⟨b⟩ := h.exists_os_basis y.support
  let e : Basis (Fin l) F (DualFibre W y) :=
    (Pi.basisFun F _).map (coordinates y.evalOs b).symm
  refine ⟨e.det,fun he => ?_⟩
  exact one_ne_zero (e.det_self.symm.trans (DFunLike.congr_fun he ⇑e))

omit [Fintype I] in
lemma sample (t : I → M.Hom P.toMod) (q : DualFibre W y [⋀^Fin l]→ₗ[F] F) (k : Fin l → I) :
    q.compLinearMap (project f φ y) (formAt t (f.pt y) ∘ k) =
      q (formAt (restrict f φ ∘ t) y ∘ k) :=
  congrArg q (funext fun i => project_form f φ y t (k i))

lemma plucker_ne (h : W.VBOfRank l)
    (ht : ∀ z, Submodule.span (Y.Os z) (Set.range (forms (restrict f φ ∘ t) z)) = ⊤)
    {q : DualFibre W y [⋀^Fin l]→ₗ[F] F} (hq : q ≠ 0) :
    q.compLinearMap (project f φ y) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := plucker_eval h (restrict f φ ∘ t) y q hq
  obtain ⟨j,hj⟩ := (minors_generate h _ ht).exists_isUnit y.support
  intro hq'
  have eq := (sample f φ y t q j).trans (he j)
  rw [hq',AlternatingMap.zero_apply] at eq
  exact mul_ne_zero hc ((hj.map y.evalOs).ne_zero) eq.symm

/-- Exact equality at every place, including the bad primes. -/
lemma norm_eq [NumberField F] (v : Place F)
    (a : J → X.Raw) (t : I → M.Hom P.toMod) (q : DualFibre W y [⋀^Fin l]→ₗ[F] F) :
    exteriorNorm a t (f.pt y) v (q.compLinearMap (project f φ y)) =
      wedgeNorm l (y.eval ∘ fun j => f.rawMap (a j))
        (fun k => q (formAt (restrict f φ ∘ t) y ∘ k)) v := by
  have ha : (f.pt y).eval ∘ a = y.eval ∘ (fun j => f.rawMap (a j)) :=
    funext fun j => Scheme.pt.eval_pt f y _
  rw [exteriorNorm,ha,funext (sample f φ y t q)]

end Subbundle

open Subbundle

variable [Field K] [NumberField K] [IsIntegral X] [IsIntegral Y]
  {π : X ⟶ Sp K} [IsProper π] {D : Set X}

/-- §7, moving lines (l = 1) and subspaces. One can take Y to be the
Grassmannian over X, W the tautological subbundle and g' a height for
its determinant. Uniform in all lifts y and all their Plücker vectors.
No genericity or height bound is required for y itself. -/
theorem movingHeight {A ι : Type} [Fintype A] {u : Ultrafilter ι} {E : ι → Type}
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] {x : ∀ i, X.pt (E i)} {r : ℕ}
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hd : ∀ i, finrank ℚ (E i) ≤ r) (snc : SNC π D) (R : ReductionModel π)
    {a : J → X.Raw} {s : A → (logCotangent π D).Raw}
    {t : I → (logCotangent π D).Hom P.toMod}
    (ha : P.Generates a) (hs : System (logCotangent π D) P s)
    (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤)
    {H : ι → ℝ} (hh : Tendsto H u atTop) {B : X.Line} (hB : Big B)
    {g : X → ℝ} (wg : IsWeil B g) (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i).support ≤ c * H i)
    [IsProper f] (φ : W.Hom (f.map𝒪.pullMod (logCotangent π D))) (hp : Split f φ)
    (h : W.VBOfRank l) {g' : Y → ℝ} (wg' : IsWeil W.detLine g') (N : ℕ) :
    ∃ (n : ℕ) (U : Cover π D n) (B' : ι → ℝ), Tendsto (fun i => B' i / H i) u (𝓝 0) ∧
      ∀ᶠ i in u, ∀ y : Y.pt (E i), f.pt y = x i →
        ∀ q : DualFibre W y [⋀^Fin l]→ₗ[E i] E i, q ≠ 0 →
        g' y.support ≤ Real.log |(NumberField.discr (E i) : ℝ)| / finrank ℚ (E i) +
          detectedCount N (fun z => Detects R D a s t U (f.pt y) z
            (q.compLinearMap (project f φ y))) + B' i := by
  have := snc.smooth
  obtain ⟨d,hd'⟩ := constRdim π
  have ht' := restrict_span f φ (logCotangent.vb snc hd') hp ht
  obtain ⟨C,hC⟩ := determinant_height h _ (f ≫ π) wg' (ha.pull f) ht'
  obtain ⟨n,U,Z,hZ,hM⟩ := moving hx hd snc R ha hs ht hh hB wg hg l N
  refine ⟨n,U,fun i => Z i + C,?_,?_⟩
  · simpa only [add_div,add_zero] using hZ.add ((tendsto_const_nhds (x := C)).div_atTop hh)
  filter_upwards [hM] with i hi y hy q hq
  rw [← hy] at hi
  have h₀ := hi _ (plucker_ne f φ y h ht' hq)
  simp_rw [norm_eq f φ y] at h₀
  have h₁ := (abs_le.mp (hC y q hq)).2
  linarith only [h₀,h₁]

section TopDegree
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
open scoped Classical
variable (R : ReductionModel π)

omit [IsIntegral X] [IsProper π] in
lemma detectedCount_le {F : Type} [Field F] [NumberField F] {x : X.pt F}
    (h : IsClosed D) (hx : x.support ∉ D) (N : ℕ) {test : FinPlace F → Prop}
    (ht : ∀ w, test w → R.contact D x w) :
    detectedCount N test ≤ R.count D x := by
  have hf := R.finite_contact centerSpec h x hx
  unfold detectedCount ReductionModel.count
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine finsum_le_finsum (hf.subset ?_) (hf.subset ?_) ?_
  · intro w hw
    by_contra hn
    exact hw (ite_eq_right (fun h => hn (ht _ h.2)))
  · intro w hw
    by_contra hn
    exact hw (ite_eq_right hn)
  intro w
  dsimp only
  by_cases hw : N < w.resPrime.val ∧ test w
  · rw [ite_eq_left hw,ite_eq_left (ht _ hw.2)]
  rw [ite_eq_right hw]
  split
  · have h0 := mul_pos w.place.weight_pos (ArithmeticJacobian.step_fin_pos w)
    rw [ArithmeticJacobian.weight_mul_step] at h0
    by_contra! hl
    exact h0.not_ge (div_nonpos_of_nonpos_of_nonneg hl.le (Nat.cast_nonneg _))
  · exact le_rfl

omit [IsProper π] in
/-- Proposition 9.1 directly from the geometric short basis.
The top exterior power converts the operator estimate into the log
canonical height. We only use detection ⇒ contact. -/
theorem asymptotic [IsProjective π] (snc : SNC π D)
    {ι : Type} {u : Ultrafilter ι} {E : ι → Type}
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] {x : ∀ i, X.pt (E i)} {r : ℕ}
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hd : ∀ i, finrank ℚ (E i) ≤ r)
    {H : ι → ℝ} (hh : Tendsto H u atTop) {B : X.Line} (hB : Big B)
    {g : X → ℝ} (wg : IsWeil B g) (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i).support ≤ c * H i)
    {f : X → ℝ} (wf : IsWeil (logCanonical π D) f) :
    ∃ Z : ι → ℝ, Tendsto (fun i => Z i / H i) u (𝓝 0) ∧
      ∀ᶠ i in u, f (x i).support ≤ logDiscr (E i) + R.count D (x i) + Z i := by
  have := snc.smooth
  have := IsProjective.isProper π
  obtain ⟨n,hn⟩ := constRdim π
  have hv := logCotangent.vb snc hn
  obtain ⟨P,J,_,m,d,a,s,t,ha,hs,ht⟩ := exists_system snc
  obtain ⟨C,hC⟩ := determinant_height hv t π
    (heightSpec.iso wf (snc.logCanonical_iso ⟨n,hn⟩)) ha ht
  obtain ⟨l,U,Z,hZ,h⟩ := moving hx hd snc R ha hs ht hh hB wg hg n 0
  refine ⟨fun i => C + Z i,?_,?_⟩
  · simpa only [add_div,zero_add] using ((tendsto_const_nhds (x := C)).div_atTop hh).add hZ
  have he := generic_avoid snc.isClosed (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  filter_upwards [h,hx.eventually (snc.isClosed.isOpen_compl.mem_nhds he)] with i hi hxi
  obtain ⟨q,hq⟩ := Subbundle.exists_plucker (x i) hv
  have hl := le_add_of_sub_left_le ((abs_le.mp (hC (x i) q hq)).2)
  have h' := (hi q hq).trans (add_le_add_left
    (add_le_add_right (detectedCount_le R snc.isClosed hxi 0
      (test := fun w => Detects R D a s t U (x i) w q) (fun w hw => hw.1)) _) _)
  rw [add_comm C,← add_assoc]
  exact hl.trans (add_le_add_left h' C)

end TopDegree
end VojtaGVF.LogFibre
