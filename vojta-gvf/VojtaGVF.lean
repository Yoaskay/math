import VojtaGVF.Moving
import VojtaGVF.MovingExample
import VojtaGVF.Elimination
import OAI.NumberTheory.Vojta.Unbounded.Switch.CriticalValues
import VojtaGVF.TensorPrice
import VojtaGVF.TensorEntropy
import VojtaGVF.GermField
import VojtaGVF.Locus
import VojtaGVF.Metrized
import VojtaGVF.ModelExtension
import VojtaGVF.ReducedEquations
import VojtaGVF.FibreAlgebra
import VojtaGVF.ProjectiveMarks
import VojtaGVF.Projection
import VojtaGVF.MovingQuadratic
import VojtaGVF.Normalization
import VojtaGVF.GenericSubsequence
import VojtaGVF.IntrinsicLimit
import VojtaGVF.GeometricTheorem
import VojtaGVF.ProjectiveLine
import VojtaGVF.SeparatedCharts
import VojtaGVF.PointLimit
import VojtaGVF.Specialization
import VojtaGVF.Determinant
import VojtaGVF.PrimeWindow
import VojtaGVF.GainObstruction
import VojtaGVF.ChartNorm
import VojtaGVF.Coefficients
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open VojtaGVF Lean Elab Command

/-!
# 退化による切断高さ不等式の検証

`lake build` の既定ターゲット。検証対象の定理は下の一覧と末尾の #check を参照。
各主張の仮定は定理の型に残る。特に、同時計数には代数的独立性、
(9.4) の右辺の積分表示には判別式の増大条件を課す。

* 主定理では自前の測度と完備剰余体、中国剰余定理による補間、OAI の三標点評価を
  使い、動く直線、有理点の短い基底、有界次数への降下、各数体での行列式評価を
  経て式 (9.4) に至る。もう一つの証明 LogFibre.theoremA では定理 7.3 の接ベクトルと
  命題 9.1 を使う。スキーム上の帰着・変換には OAI の既存の補題を再利用。
* 定理 3.1、§4 の選択評価、§5 の小さい係数体上の不等式は、有理数列に素数の
  積を一つ添加し、最高次外積にテンソル評価を適用して証明。有界次数版は使わない。
* §12.1 の (P1) は共通のファイバー上の余剰、素数の分類、有限回避から直接示す。
  さらに (P1) を整数行列の対数ヤコビアンで排除し、定理 3.1 を再び得る。
  この経路が最初の同時計数定理の証明を使っていないことも確認する。
* 以下では宣言の公理と import 先を検査し、さらに主要定理の証明項をたどる。
  原稿の任意の境界モデル版は BoundaryModel.main、型の照合用は
  truncated_height_inequality。原稿との対応や定式化の範囲は LEAN.md に記載。
-/

/-! ## 原稿の三つの主張

以下は個別に証明した定理を使い、仮定と量化の順序をこのファイル上で
明示したもの。式を開いた後の型でも証明が通ることを確かめる。
-/

namespace VojtaGVF.Statement
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

section Main
open OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

/-- (V) 絶対判別式の規約。F は K(x)。境界の閉モデル B を固定し、
高さの代表を選ぶ前に例外集合 Z を決める。 -/
theorem vojta {K : Type} [Field K] [NumberField K] (X : Scheme.{0}) (π : X ⟶ sp K)
    [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (hD : HasNormalCrossings D)
    (A : X.Modules) (hA : IsLine A) (big : Big π A)
    (M : CountingModel π) (B : Set M.Y) (hB : IsClosed B) (hBD : M.j ⁻¹' B = D.support)
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ h_KD h_A : AlgPt π → ℝ, Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ (x : AlgPt π) (P : FieldOfDefinition x),
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + BoundaryModel.count M B P.desc + ε * h_A x + C := by
  obtain ⟨Z,hZ,ne,hd,h⟩ := BoundaryModel.main D hD hA big r hr hε
  refine ⟨Z,hZ,ne,hd,fun f g hf hg => ?_⟩
  obtain ⟨C,hC⟩ := h f g hf hg M 0
  exact ⟨C, by simpa only [sub_zero] using hC B hB hBD⟩

-- OpenAI が独立に定義した命題に、そのまま二つの証明を代入できる。
example : TruncatedHeightInequality := VojtaGVF.truncated_height_inequality
example : TruncatedHeightInequality := LogFibre.theoremA

end Main
section Limit
open OAI.NumberTheory.Vojta.Geometry
open Adelic

set_option maxHeartbeats 550000 in
/-- §§1–2 高さと切断計数。同じ空間と測度を先に選び、全ての有限タプル、
斉次方程式系、代表列に使う。切断幅は各点の完備剰余体から求める。 -/
theorem degeneration {ι E : Type} {F : ι → Type} [Field E] [Countable E]
    [∀ n, Field (F n)] [∀ n, NumberField (F n)] {u : Ultrafilter ι} {H : ι → ℝ}
    (hh : Tendsto H u atTop) (e : E →+* Global.L F hh) :
    let φ := (Ultrafield.bddHeight hh).subtype.comp e
    ∃ S : System u H φ,
      (∀ (I : Type) [Fintype I] (x : I → E), x ≠ 0 →
        Global.h hh (e ∘ x) = ↑(∫ v, logMax (S.abs v) x ∂S.D.μ)) ∧
      (∀ a, (∫ v, Real.log (S.abs v a) ∂S.D.μ) = 0) ∧
      ∀ (I J : Type) [Fintype I] [Fintype J] (x : I → E), x ≠ 0 →
      ∀ (P : J → MvPolynomial I E) (d : J → ℕ), (∀ j, (P j).IsHomogeneous (d j)) →
      ∀ (hn : ∃ j, MvPolynomial.eval x (P j) ≠ 0) (X : I → ∀ n, F n)
        (C : ∀ j, Projective.terms P j → ∀ n, F n),
        (∀ t, Ultrafield.mk (X t) = φ (x t)) →
        (∀ j t, Ultrafield.mk (C j t) = φ (Projective.coeffs P j t)) →
        let depth v := Projective.weil P d x hn (S.abs v)
        Tendsto (fun n => (∑ᶠ w : Place (F n), w.weight *
          Projective.primitiveCount w (Projective.exps P) (fun t => X t n) (fun j t => C j t n)) /
            H n) u (𝓝 (∫ v, cutoff (depth v) (S.spacing v) ∂S.D.μ)) := by
  obtain ⟨S,h₁,h₂,_⟩ := jointSpace hh e (fun _ : Empty => 0) (fun j => j.elim)
  refine ⟨S,h₁,h₂,?_⟩
  intro I J _ _ x hx P d hd hn X C hX hC
  have h := (Projective.homogeneous_cutoff P S.asLimit d hd hx hn hX hC).2.2
  have hγ (v : Fibre u F) : Joint.gap S.asLimit v = S.spacing v :=
    tendsto_nhds_unique (Joint.gap_limit S.asLimit v) (S.spacing_limit v)
  rw [show S.spacing = (fun v => Joint.gap S.asLimit v) from funext fun v => (hγ v).symm]
  exact h

end Limit

open Marked Sequences in
/-- 定理 3.1（原論文の定理 2.3）。第 i 因子の標点数は 1 + #Jᵢ なので
係数が #Jᵢ − 1 になる。B n は全因子での接触素数の和集合。 -/
theorem joint {ι I : Type} {J : I → Type} [Fintype I] [Nonempty I]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    {u : Ultrafilter ι} {H : ι → ℝ} {P : ι → Marks ℚ J} {X : ι → I → ℚ}
    (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (hp : ∀ i j, Tendsto (fun n => projectiveHeight (coeff (P n i j)) / H n) u (𝓝 0))
    (hm : ∀ᶠ n in u, Separated (P n)) :
    ∃ (B : ι → Finset Nat.Primes) (a : I → ℝ) (r : ℝ),
      (∀ᶠ n in u, Regular (P n) (X n) ∧ ∀ p, p ∈ B n ↔ hits (vp p) (P n) (X n)) ∧
      (∀ i, Tendsto (fun n => height (X n i) / H n) u (𝓝 (a i))) ∧
      Tendsto (fun n => (∑ p ∈ B n, Real.log (p.val : ℝ)) / H n) u (𝓝 r) ∧
      ∑ i, ((Fintype.card (J i) : ℝ) - 1) * a i ≤ r := by
  obtain ⟨hr,a,r,ha,ht,hle⟩ := twoScales hh hh (.of_forall fun _ => le_rfl) hb hy hp hm
  let B n := if h : Regular (P n) (X n) then (primes_finite h).toFinset else ∅
  refine ⟨B,a,r,?_,ha,ht.congr' ?_,hle⟩
  · filter_upwards [hr] with n hn
    exact ⟨hn, fun p => by simp [B,hn]⟩
  filter_upwards [hr] with n hn
  simp only [B,dite_eq_left hn,radical_eq hn]

end VojtaGVF.Statement

/-! ## 節ごとの検証と証明の依存関係 -/

open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory
open OAI.NumberTheory.Vojta.Unbounded

run_cmd do
  let a ← getConstInfo ``Marked.joint
  let b ← getConstInfo ``Marked.joint_by_preparation
  unless a.type == b.type do
    throwError "定理 3.1 の二つの証明で定理の型が一致しない"
  logInfo "✓ 定理 3.1 の二つの証明で型が一致"

set_option maxHeartbeats 9900000 in
run_cmd do
  let groups : List (String × Array Name) := [
    ("原稿の主張を明示した三つの定理", #[
      ``Statement.vojta, ``Statement.degeneration, ``Statement.joint]),
    ("§1　反例の列と一般点", #[``generic_neighbourhoods, ``generic_of_mem,
      ``Model.countersequence, ``dimension_zero, ``escape, ``generic_growth]),
    ("§1　点の閉包と座標体", #[``Locus.common_chart, ``Locus.ratios, ``Locus.coordinates_surjective,
      ``Locus.equations, ``Locus.factor, ``Locus.closure_range, ``Locus.function_field, ``Locus.geometric,
      ``Locus.image, ``Locus.over_rat, ``Locus.over_small]),
    ("§1　高さ・定数体", #[``Global.gvf, ``Global.represented, ``Global.small_iff,
      ``Sequences.root_bound, ``Sequences.small_relativelyClosed, ``Sequences.bdd_relativelyClosed,
      ``Sequences.bdd_algClosed, ``Sequences.rat_relativelyClosed, ``Arch.comparison, ``PrimeExample.norm_one_large,
      ``Constants.coefficient_mem, ``Constants.basis, ``Constants.compositum, ``Constants.tuple_height]),
    ("§2　高さから切断計数を復元できない例", #[``LineDegree.primitive_max, ``LineDegree.primitive,
      ``LineDegree.degree_formula, ``PrimeExample.count_power, ``PrimeExample.primes,
      ``PrimeExample.same_heights, ``PrimeExample.no_recovery,
      ``Distribution.graph_patch, ``Distribution.Layer.graph_mass, ``Adelic.System.graph_log,
      ``Adelic.System.graph_gap, ``LineDegree.cyclic, ``PrimeExample.atom, ``PrimeExample.different_groups]),
    ("§2　有界直積と完備剰余体", #[``Bounded.complete, ``Bounded.bounded_iff, ``Bounded.contractive_iff,
      ``Bounded.spectrumHomeomorph, ``Bounded.spectrum_eval, ``Bounded.kernel_maximal,
      ``Bounded.dense_specialize, ``Bounded.specialize_lim, ``Bounded.embed,
      ``Adelic.System.complete, ``Adelic.System.spectrumFibre]),
    ("§2　ファイバー上の同時特殊化", #[``Bounded.vanishing, ``Bounded.evaluate,
      ``Adelic.System.vanishing_iff, ``Adelic.System.unclamped, ``Adelic.System.lift,
      ``Adelic.System.diagonal_unit, ``Adelic.System.sectionMap, ``Adelic.System.embed,
      ``Adelic.System.embed_log, ``Adelic.System.ultrametric]),
    ("§2　ファイバー上の商環のスペクトルとノルム", #[
      ``Bounded.closed_vanishing, ``Bounded.complete_restricted, ``Bounded.SectionSpectrum,
      ``Bounded.sectionHomeomorph, ``Bounded.norm_max, ``Adelic.System.section_complete,
      ``Adelic.System.sectionSpectrum, ``Adelic.System.section_eval, ``Adelic.System.section_max,
      ``Adelic.System.section_limit]),
    ("§2　測度と同時実現", #[``Distribution.Mass.measure, ``Distribution.Mass.restrict,
      ``Distribution.Window.measure_limit, ``Distribution.Window.density,
      ``Distribution.Layer.weighted_limit, ``Distribution.Window.withDensity,
      ``Distribution.density_ext, ``Distribution.exponential_limit, ``Distribution.Mass.recover,
      ``Distribution.Mass.escape_criterion, ``Distribution.Mass.ac_iff_tail,
      ``Distribution.scaled_measure, ``Adelic.jointSpace, ``Adelic.jointWindows, ``Adelic.System.units,
      ``Adelic.System.formula, ``Joint.heightIntegral]),
    ("§2　素点集合ごとの有界直積と測度", #[``Distribution.stone_embedding,
      ``Distribution.bounded_extension, ``Distribution.Mass.stone_limit,
      ``Distribution.Mass.support, ``Distribution.Mass.stone_restrict,
      ``Distribution.PrimeWindow.complete, ``Distribution.PrimeWindow.spectrum,
      ``Distribution.PrimeWindow.unit_step, ``Distribution.PrimeWindow.place_mass,
      ``Distribution.PrimeWindow.inclusion_eq, ``Distribution.PrimeWindow.padded_eq,
      ``Distribution.PrimeWindow.density]),
    ("§2　局所的な規格化の変更", #[``Distribution.Layer.share_add,
      ``Distribution.Layer.measure_change, ``Distribution.Layer.rescale, ``Distribution.Layer.same_measure,
      ``Adelic.System.log_change, ``Adelic.System.gap_change, ``Adelic.System.cutoff_change]),
    ("§2　評価体を拡大したときの切断と判別式", #[
      ``Tower.step_map, ``Tower.step_loss, ``Tower.local_mass, ``Tower.height, ``Tower.count_loss,
      ``Tower.count_bounds, ``Tower.count_eq_iff, ``Tower.relative_disc, ``Tower.relative_bounds,
      ``Tower.count_plus_disc, ``Tower.exists_integer, ``Tower.fixed_unramified,
      ``Tower.fixed_compositum, ``Tower.moving_quadratic]),
    ("§2　評価体を拡大したときの測度の押し出し", #[
      ``Tower.onto, ``Tower.projects, ``Tower.push, ``Tower.le_degree, ``Tower.indices,
      ``Tower.push_cutoff, ``Tower.project_sections, ``Tower.count_limit, ``Tower.fixed_limit]),
    ("§2　有限表示・生成切断列の比較", #[``Specialization.spread, ``Specialization.prescribe,
      ``Specialization.good_reduction, ``Specialization.cost_bound,
      ``LinearSystem.height_upper, ``LinearSystem.height_eq, ``LinearSystem.height_products,
      ``LinearSystem.comparison, ``LinearSystem.count_lim, ``LinearSystem.count_eq,
      ``LinearSystem.multiplicity_lim, ``LinearSystem.count_le]),
    ("§2　スキーム上の比較と台", #[``Intrinsic.finite_pattern, ``Intrinsic.realize,
      ``Intrinsic.contact_le, ``Intrinsic.effective, ``Intrinsic.frame_iff, ``Intrinsic.generators,
      ``Intrinsic.difference, ``Intrinsic.pull_height, ``Intrinsic.pull_count, ``Intrinsic.support,
      ``Intrinsic.sections_effective, ``Intrinsic.add, ``Intrinsic.pull, ``Intrinsic.ample_bound,
      ``Intrinsic.rational_map, ``Intrinsic.cartier, ``Intrinsic.same_support, ``Intrinsic.reduced_section,
      ``Intrinsic.pull_reduced, ``Intrinsic.trivial_degree]),
    ("§2　値群と切断", #[``Bounded.gamma_limit, ``Bounded.gamma_continuous,
      ``gamma_top_iff, ``Bounded.Mesh.dense, ``Bounded.Mesh.discrete, ``Joint.gap_limit,
      ``Projective.cutoff_formula, ``Projective.discrete_of_contributes]),
    ("§2　斉次多項式の原始化と被約閉集合", #[
      ``Projective.Normalizer.primitive, ``Projective.reduction_iff, ``Projective.meet_iff,
      ``Projective.cutoff_test, ``Projective.homogeneous_test, ``Projective.homogeneous_cutoff,
      ``Projective.continuous_weil, ``Projective.reduce_all, ``Projective.sameLocus_iff,
      ``Projective.SameLocus.ae, ``Projective.SameLocus.discrepancy]),
    ("§3　動く標点の同時計数", #[``Avoid.transcendental, ``Marked.determinant, ``Marked.atlas_le,
      ``Marked.unionIntegral, ``Marked.integralBound, ``Marked.joint, ``Marked.JointBound.eventually,
      ``Marked.incidence, ``Marked.radical_eq, ``Marked.JointBound.window,
      ``Marked.contact_limit, ``Marked.contact_measure, ``Marked.JointBound.onFibre,
      ``Marked.joint_on_fibre]),
    ("§3　射影直線の有限集合と剰余体での一致", #[
      ``Marked.PLine.reducePair_eq, ``Marked.PLine.affine, ``Marked.PLine.hit_iff,
      ``Marked.PLine.independent, ``Marked.PLine.distinct, ``Marked.PLine.joint_projective]),
    ("§3　係数体を ℚ に弱めたときの反例", #[``MovingExample.contacts, ``MovingExample.count_le,
      ``MovingExample.heights, ``MovingExample.relation, ``MovingExample.fields, ``MovingExample.counterexample]),
    ("§4　非分裂の被約因子と標点の引き戻し", #[``Marked.split_values,
      ``Marked.split_fibre, ``Marked.SplitFibre.reduced, ``Marked.SplitFibre.divides,
      ``Marked.SplitFibre.numerator, ``Marked.polynomial_basis, ``Marked.ramification,
      ``Marked.split_contact, ``Marked.split_bound, ``Marked.remove_extra,
      ``Marked.nonsplit, ``Marked.meets_iff, ``Marked.nonsplit_limit]),
    ("§4　変数の分離したチャートと式 (4.1)", #[``Marked.SplitFibre.dlog_fraction,
      ``Marked.separated_envelope, ``Marked.divisor_excess, ``Marked.separated_limit]),
    ("§4　根の近くでの対数微分", #[``RootEstimate.nonarchimedean, ``RootEstimate.archimedean,
      ``RootEstimate.factor_pos, ``RootEstimate.factor_eq_one, ``RootEstimate.gain]),
    ("§4、付録 C　中国剰余定理と有限回避", #[``CRT.finite_cost, ``CRT.moduli, ``CRT.progression,
      ``CRT.precision_candidates, ``CRT.candidates, ``CRT.limited, ``CRT.transcendental, ``CRT.sequential, ``CRT.Fits.finite,
      ``CRT.Fits.infinite, ``CRT.Fits.comparison, ``CRT.switching]),
    ("§4　動く係数の補間と新しい素数", #[``Bonus.step_le, ``Bonus.exceptions, ``Bonus.Pays.cover,
      ``Bonus.finite_bonus, ``Bonus.Lower.jacobian, ``Bonus.jacobians, ``Bonus.compose,
      ``Bonus.Valid.basis, ``Bonus.Valid.pullback, ``Bonus.Valid.bonus, ``Bonus.parameter,
      ``Switch.Critical.exists_monic_lower_degree, ``Bonus.monic, ``Bonus.similarity, ``Bonus.Change.valid,
      ``Bonus.Change.at_minus, ``Bonus.blend_ends, ``Bonus.Change.split_ends, ``Bonus.Ends.weak,
      ``Bonus.interpolate, ``Bonus.Generator.det, ``Bonus.Word.basis, ``Bonus.Word.scale,
      ``Bonus.Word.shear, ``Bonus.Word.monic, ``Bonus.Lower.generated]),
    ("§4　固定係数の生成元から有理チャートへ", #[``Switching.parameters,
      ``Switching.avoid_countable, ``Switching.generic, ``Switching.interpolate, ``Switching.canSwitch,
      ``Switch.interpolation_one, ``Switch.interpolation_monic, ``Switch.Stage.exists_admissible_extension,
      ``Switch.separatedJacobianBound, ``Switch.Stage.generatedJacobianBound, ``Switching.generated,
      ``Switch.valuativeDomination, ``Switching.rational]),
    ("§5　動く係数の生成元による支配", #[``Bonus.Eliminate.proj_log, ``Bonus.Eliminate.tower,
      ``Bonus.Eliminate.capture, ``Bonus.Word.relative_ne, ``Bonus.word_at, ``Charts.uniform_domination]),
    ("§4　代数拡大・対数ヤコビアンの選択", #[``Bounded.finitePart, ``Bounded.algebraic_embed,
      ``Adelic.Extension.specialize, ``Adelic.Extension.restrict_abs, ``Marked.mixed_det,
      ``Charts.relative_square, ``Charts.relative_span, ``Charts.valuative, ``Charts.dominate,
      ``Charts.finite_domination,
      ``Charts.relative_bound, ``Charts.finite_coefficients, ``Charts.jacobian_limit,
      ``Charts.selection, ``Charts.jacobian]),
    ("§§3–5　有理数列の対数ヤコビアン", #[``measuredLimit, ``Joint.chart_tensor,
      ``Joint.bestRational, ``Joint.chartIntegral]),
    ("§5　小さい係数体上の SNC 対", #[``SmallField.finite_tests, ``SmallField.finite_model,
      ``SmallField.descend_cover, ``SmallField.frame_le, ``SmallField.bound, ``SmallField.generated,
      ``SmallField.snc_cover, ``SmallField.rational, ``SmallField.projective,
      ``SmallField.logarithmic, ``SmallField.rational_base]),
    ("§5・付録 C　モデル上の高さと計数の極限", #[``Intrinsic.local_agreement,
      ``Intrinsic.count_comparison, ``Intrinsic.generic_point, ``Intrinsic.line_limit,
      ``Intrinsic.reduced_limit, ``Intrinsic.rational_limits, ``Intrinsic.rational_limsup]),
    ("§5　係数の微分と式 (5.1)", #[``Coefficients.coefficient_basis, ``Coefficients.mixed_det,
      ``Coefficients.monomial_mem, ``Coefficients.jacobian, ``Coefficients.dcoeff,
      ``Coefficients.comparison, ``Coefficients.rational]),
    ("§6　余接の行列式・留数と幾何的成分", #[``Intrinsic.equations, ``Intrinsic.finite_union,
      ``Stage.change_total, ``Intrinsic.extend_line, ``Intrinsic.extend_count, ``Intrinsic.component_bound,
      ``Cotangent.tensor_ne, ``Cotangent.enlarge, ``Cotangent.pins, ``Cotangent.wedge_le,
      ``Cotangent.centre, ``Cotangent.integral, ``Cotangent.slope, ``Cotangent.ZeroResidue.vanish,
      ``Cotangent.remove_poles, ``Cotangent.Residues.regular, ``Cotangent.residue_bound,
      ``Cotangent.InDet.integral, ``Cotangent.InDet.coord, ``Cotangent.LogStalk.frame,
      ``LogFibre.identify, ``LogFibre.toGeneric_dlog, ``LogFibre.line_frame,
      ``Cotangent.LogStalk.exterior, ``Cotangent.ResiduesSupportedOn.stalk,
      ``Cotangent.mapped_bound, ``Cotangent.line_bound, ``Cotangent.geometric_bound]),
    ("§6　連接層から行列式と成分を構成", #[``Coherent.exterior_fp, ``Coherent.dual_fp,
      ``Coherent.dual_free, ``Coherent.dual_rank_one, ``Coherent.generator, ``Coherent.det_exists,
      ``Coherent.IsDet.inclusion, ``Cotangent.branches_maximal, ``Cotangent.branches_finite,
      ``Cotangent.branches_iff, ``Cotangent.branches_iff_pole, ``Cotangent.baseChange_iff,
      ``Cotangent.components, ``Cotangent.coherent_bound, ``Cotangent.component_sum,
      ``Cotangent.coherent_components, ``Cotangent.line_components]),
    ("§7　行列式の高さとノルムの双対性", #[``LogFibre.finite_wedge, ``LogFibre.sum_wedge,
      ``LogFibre.height_wedge, ``LogFibre.minor_eval, ``LogFibre.minors_regular, ``LogFibre.minors_generate,
      ``LogFibre.plucker_eval, ``LogFibre.determinant_height, ``LogFibre.controlled,
      ``LogFibre.operator_bound, ``LogFibre.forms_bound, ``LogFibre.dual_bound, ``LogFibre.good_dual]),
    ("§7　チャート上の一様評価", #[``LogFibre.lift_center, ``LogFibre.chart_uniform,
      ``LogFibre.Presentation.near, ``LogFibre.Presentation.wedges_gen, ``LogFibre.Presentation.exterior_eq,
      ``LogFibre.Presentation.pull_eq, ``LogFibre.chart_operator]),
    ("§7　動く直線と留数の打ち消し", #[``MovingLine.detected, ``MovingLine.cancelled,
      ``MovingLine.local_bound, ``MovingLine.form_ne, ``MovingLine.integral, ``MovingLine.bounded,
      ``MovingLine.compare, ``MovingLine.count_div, ``MovingLine.degree_div, ``MovingLine.uniform]),
    ("§7　動く部分空間と行列式の高さ", #[``LogFibre.pole, ``LogFibre.detects_iff,
      ``LogFibre.visible_line, ``LogFibre.normalizer, ``LogFibre.weighted_residues, ``LogFibre.moving, ``LogFibre.Subbundle.restrict_span,
      ``LogFibre.Subbundle.project_form, ``LogFibre.Subbundle.exists_plucker,
      ``LogFibre.Subbundle.plucker_ne, ``LogFibre.Subbundle.norm_eq, ``LogFibre.movingHeight]),
    ("§7　射影空間上の直線の評価", #[``LogFibre.CotangentLine, ``LogFibre.lineHeight,
      ``LogFibre.lineDetects, ``LogFibre.lineDetects_mk, ``LogFibre.lineHeight_mk,
      ``LogFibre.tautological, ``LogFibre.rational_lines]),
    ("§9　最高次外積からの漸近不等式", #[``LogFibre.detectedCount_le, ``LogFibre.asymptotic]),
    ("§7　有理点の短い基底", #[``Short.Congruent.mod_p, ``Short.clearing_away,
      ``Short.rational_dual, ``Short.test_dual, ``Short.dual_constraints, ``Short.minimum,
      ``Short.transfer, ``Short.stage, ``Short.rational, ``Short.slow, ``Short.sequence]),
    ("§§7–8　分岐を含む Euler ベクトル", #[``Tame.make_derivation, ``Tame.mod_eq, ``Tame.digit,
      ``Tame.generates, ``Tame.raw_symbol, ``Tame.normalized, ``Tame.log_symbol, ``Tame.integral_log,
      ``Tame.unique, ``Tame.extension, ``Tame.local_formula, ``Tame.power_unit, ``Tame.rational, ``Tame.reduction]),
    ("§7　接格子の商と剰余体での留数", #[``LogFibre.norm_smul, ``LogFibre.norm_add,
      ``LogFibre.reduce_eq_iff, ``LogFibre.unique_class, ``LogFibre.congruence_iff,
      ``LogFibre.short_iff, ``LogFibre.modCoordinates_bijective, ``LogFibre.EulerClass.coordinates,
      ``LogFibre.Good.contact, ``LogFibre.EulerClass.orders, ``LogFibre.EulerClass.vanishes_iff,
      ``LogFibre.EulerClass.ordinary_zero, ``LogFibre.EulerClass.unramified]),
    ("§8　対数微分の関係式を p を法として移す", #[``Tame.hull_degree, ``Tame.realize, ``Tame.refine_fields,
      ``Tame.eliminate, ``Tame.evaluate, ``Tame.descend, ``Tame.relation]),
    ("§8　有理数列からの有限拡大とチャート選択", #[``Descent.algebraic, ``Descent.rational_base,
      ``Descent.finite_cover, ``Descent.expansions, ``Descent.maximal, ``Descent.extend_coord,
      ``Descent.bound_rows, ``Descent.integral_of_bound]),
    ("§8　Euler ベクトルの持ち上げと合同", #[``Descent.ord_eq, ``Descent.ord_rat,
      ``Descent.uniform_relation, ``Descent.theta_integral,
      ``Descent.uniform_reduction, ``Descent.prime_unique, ``Descent.push, ``Descent.pair_mod,
      ``Descent.clear_integral, ``Descent.at_stage, ``Descent.raw_short]),
    ("§8　有界次数の短い基底", #[``Descent.select_vectors, ``Descent.full_rank, ``Descent.dlog_pull,
      ``Descent.specialize_rank, ``Descent.specialize_dlog, ``Descent.descend_family,
      ``Descent.short_over, ``Descent.short_basis]),
    ("§§7–8　対数接空間での短い基底", #[``LogFibre.spread_frame, ``LogFibre.short,
      ``LogFibre.frame_cover, ``LogFibre.norm_comparison, ``LogFibre.compares_zero,
      ``LogFibre.transitions, ``LogFibre.euler_at, ``LogFibre.IsEuler.unique, ``LogFibre.EulerLift.reduction,
      ``LogFibre.exists_metrics, ``LogFibre.exists_system, ``LogFibre.short_in_cover, ``LogFibre.short_tangent]),
    ("§9　短い基底による行列式評価", #[``Descent.det_finite, ``Descent.det_infinite,
      ``Descent.sum_det, ``Descent.factor, ``Descent.stage_jacobian, ``Descent.det_eval,
      ``Descent.tame_jacobian, ``shortJacobian]),
    ("§9　境界と判別式", #[``penalty_limit, ``stable_excess, ``ram_limit, ``Different.bounded,
      ``Adelic.System.discriminant, ``Adelic.final_formula]),
    ("§9　モデル上の式 (9.4) と反例の排除", #[``Distribution.Layer.automatic,
      ``Model.frame_limit, ``Model.weil_limit, ``Model.boundary_formula, ``Joint.bestIntegral,
      ``Model.local_estimate, ``Model.atlas_formula, ``Model.atlas_upper, ``Model.bound_of_generic, ``Model.bound_atlas,
      ``Model.sncAtlas, ``Model.sncBound, ``Model.projective_of_jacobian, ``Model.properBound]),
    ("§9　主定理と帰結", #[``closedPointBound, ``algebraicPointBound, ``truncated_height_inequality,
      ``Model.growth_of_big, ``Model.snc_formula, ``Model.formula,
      ``Model.rational, ``Model.rational_limsup, ``Model.upper,
      ``escape_alg, ``prescribed_constant]),
    ("§9　計量を指定した実際の高さ公式", #[
      ``BoundaryModel.exists_data, ``BoundaryModel.exists_counting,
      ``BoundaryModel.exact_formula, ``BoundaryModel.canonical, ``BoundaryModel.metrized]),
    ("§9　任意の評価体とモデル上の中心", #[
      ``BoundaryModel.along_support, ``BoundaryModel.hit_along, ``BoundaryModel.indicator_map,
      ``BoundaryModel.extension, ``BoundaryModel.unchanged, ``BoundaryModel.extended]),
    ("§9　短い接ベクトルから主定理まで", #[``LogFibre.projective, ``LogFibre.theoremA]),
    ("§9　代数点での式 (9.4)", #[``Model.normalize_error, ``BoundaryModel.lifts_tendsto,
      ``BoundaryModel.absolute_degree, ``BoundaryModel.count_limit, ``BoundaryModel.spectral_formula,
      ``BoundaryModel.asymptotic, ``BoundaryModel.asymptotic_limsup, ``BoundaryModel.vertical_limsup]),
    ("主定理 (V)　閉モデルと垂直成分", #[``BoundaryModel.finite_extra, ``BoundaryModel.hit_iff,
      ``BoundaryModel.finite_value, ``BoundaryModel.compare, ``BoundaryModel.change,
      ``BoundaryModel.count_le, ``BoundaryModel.main, ``BoundaryModel.prescribed]),
    ("付録 C　通常の部分列から関数体を作る", #[``Subsequence.stabilize,
      ``Subsequence.Stable.prime, ``Subsequence.Stable.realize, ``Subsequence.rep_ne,
      ``Subsequence.extract, ``Subsequence.Drops.equation, ``Subsequence.light_closure,
      ``Subsequence.independent, ``Subsequence.Equation.dependent, ``Subsequence.extract_field,
      ``Subsequence.FieldData.small_iff, ``Subsequence.FieldData.bounded,
      ``Subsequence.monic_root, ``Subsequence.extension, ``Subsequence.nonzero,
      ``Subsequence.FieldData.extension_height]),
    ("付録 C　同じ部分列上での独立性", #[``Subsequence.independent_over,
      ``Subsequence.with_parameters, ``Subsequence.drops_on_subsequence,
      ``Subsequence.FieldData.thin, ``Subsequence.FieldData.independent_iff]),
    ("付録 C と本文の比較", #[``Subsequence.refineGerm, ``Subsequence.FieldData.refinement,
      ``Subsequence.FieldData.constants_iff]),
    ("付録 C　幾何学的整性と対角部分列", #[``Subsequence.generic_closed,
      ``Subsequence.rational_subsequence, ``Subsequence.diagonal, ``Subsequence.function_field]),
    ("付録 C　有限次数と通常の列", #[``Relations.independent_iff, ``Marked.twoScales,
      ``Marked.finiteCriterion, ``Marked.sequential, ``Avoid.append, ``Moving.nonzero,
      ``Moving.test_iff, ``Moving.cleared_ne, ``Moving.dominant, ``Moving.image_height]),
    ("§12.1　重複度と退化空間上の余剰", #[``Marked.realize_marks, ``Marked.primitive_spec,
      ``Marked.contact_depth, ``Marked.hits_order, ``Marked.sumDepth_eq, ``Marked.row_integral,
      ``Marked.density_formula, ``Marked.excess_integral, ``Marked.excess_on_fibre,
      ``Marked.arch_contact, ``Marked.total_row, ``Marked.balance, ``Marked.deficit_limit, ``Marked.rational_margin]),
    ("§12.1　素因数の分類と整数座標への帰着", #[``Marked.Rounding.loss,
      ``Marked.Rounding.coprime, ``Marked.Rounding.positive_degree, ``Marked.Rounding.divides,
      ``Marked.Rounding.budget, ``Marked.Rounding.bound, ``Marked.Rounding.transfer,
      ``Avoid.family, ``Avoid.scalars, ``Marked.Pairs.minimize, ``Marked.Pairs.rescale,
      ``Marked.Pairs.pull_small, ``Marked.prepare, ``Marked.P1]),
    ("§12.1 から定理 3.1 へ　整数行列の対数ヤコビアンによる別証明",
      #[``Marked.IntegerGain.finite_gain, ``Marked.IntegerGain.relative_linear,
        ``Marked.IntegerGain.linear_bound, ``Marked.IntegerGain.obstruction,
        ``Marked.Pairs.Frame.pull_coprime, ``Marked.Pairs.Frame.det_blocks,
        ``Marked.Pairs.Frame.complete, ``Marked.Preparation.Valid.gain_nonpos,
        ``Marked.joint_by_preparation]),
    ("§16　行列乗算、三点での共有、局所での合同の精度", #[
      ``TensorGeometry.contract, ``TensorGeometry.three_wires, ``TensorGeometry.matrix_price,
      ``TensorGeometry.shared_price, ``TensorGeometry.diagonal_price, ``TensorGeometry.unit_diagonal,
      ``TensorGeometry.precision]),
    ("§16　テンソルの局所比較とエントロピー評価", #[
      ``TensorGeometry.sample_le, ``TensorGeometry.cost_nonneg, ``TensorGeometry.loss_nonneg,
      ``TensorGeometry.comparison, ``TensorGeometry.good_sample, ``TensorGeometry.optimize,
      ``TensorGeometry.approximation, ``TensorGeometry.act_le, ``TensorGeometry.error_matrix,
      ``TensorGeometry.heightPrice_formula, ``TensorGeometry.entropy_bound]),
    ("§§10–14　線形形式の算術評価と三標点の入力", #[``LinearForms.JetCount.wittPolynomialBound,
      ``LinearForms.ProbePlan.savingsBound, ``LinearForms.Encoding.constantJetBound,
      ``LinearForms.Central.shiftBound, ``LinearForms.HorizontalPacket.robustPacketExistence,
      ``LinearForms.FiniteObstruction.listObstruction, ``LinearForms.uniformFormsBound,
      ``LinearForms.jointRadicalBound]),
    ("§§15–17　輸送と有限行列の障害に対する入力", #[``ABC.Polar.signs, ``ABC.Polar.polar,
      ``ABC.Transport.boxTheorems, ``ABC.Transport.Expansion.proved,
      ``LinearForms.TransportPrice.cheapTest, ``LinearForms.TransportPrice.markedTensorBound,
      ``LinearForms.TransportPrice.noTransport]),
    ("付録 D–F 関連　テンソル評価の入力（有限集合での形）", #[
      ``ExtendedRiemannHypothesis.Price.Height.heightObstruction,
      ``ExtendedRiemannHypothesis.Envelope.thermalize, ``ABC.HeightPrice.exists_price]),
    ("幾何・格子・不変式の入力", #[``heightSpec, ``countSpec, ``chartGeneratorThm, ``canonicalSpec,
      ``Transcendence.Arith.TransferLaws.real, ``InvariantTheory.tensorPrinciple,
      ``dlogIsometry, ``tensorBound])]
  let env ← getEnv
  let forbidden := #[`OAI.NumberTheory.Vojta.Main, `OAI.NumberTheory.Vojta.Geometry.HeightAndFiniteness,
    `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree,
    `OAI.NumberTheory.Vojta.Geometry.RationalReduction, `OAI.NumberTheory.Vojta.Geometry.TruncatedBound,
    `OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts,
    `OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound,
    `OAI.NumberTheory.Vojta.Unbounded.Switch.RationalJacobianBound,
    `OAI.NumberTheory.Vojta.Unbounded.RelativeJacobian]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut own : Std.HashSet Name := {}
  let mut num : Nat := 0
  let mut modules : Array String := #[]
  let mut mathlib : Nat := 0
  let mut oai : Nat := 0
  for md in env.header.modules, data in env.header.moduleData do
    if (`Mathlib).isPrefixOf md.module then mathlib := mathlib + 1
    if (`OAI).isPrefixOf md.module then oai := oai + 1
    for root in #[`Mathlib.ModelTheory, `OAI.ModelTheory, `OAI.NumberTheory.EffectiveVojta] do
      if root.isPrefixOf md.module then throwError "検証経路にないモジュール {md.module} を import"
    if forbidden.contains md.module then throwError "禁止した終点の import {md.module}"
    if (`VojtaGVF).isPrefixOf md.module then
      modules := modules.push md.module.toString
      for ci in data.constants do
        own := own.insert ci.name
        if ci.isTheorem then num := num + 1
        let extra := (← collectAxioms ci.name).filter (!allowed.contains ·)
        unless extra.isEmpty do throwError "{ci.name} は追加の公理 {extra} に依存"
  -- 一覧自身で導入した定理と補助宣言にも同じ検査をかける。
  for (n, _) in env.constants.map₂.toList do
    let extra := (← collectAxioms n).filter (!allowed.contains ·)
    unless extra.isEmpty do throwError "{n} は追加の公理 {extra} に依存"
  logInfo m!"✓ Mathlib {mathlib}、OAI {oai} モジュールを再利用。Mathlib.ModelTheory、OAI.ModelTheory、EffectiveVojta の import なし"
  for (label, names) in groups do
    for n in names do
      let extra := (← collectAxioms n).filter (!allowed.contains ·)
      unless extra.isEmpty do throwError "{n} は追加の公理 {extra} に依存"
    logInfo m!"✓ {label}\n  {String.intercalate "  " (names.toList.map (fun n => (n.replacePrefix `VojtaGVF .anonymous).toString))}"
  logInfo m!"✓ VojtaGVF の実装 {modules.size} モジュール、{own.size} 宣言（うち定理 {num}）の公理を確認"
  logInfo m!"checked-modules {String.intercalate " " modules.toList}"
  -- 証明項と定義の値をたどる。型だけでの参照は数えない。(P1) では OAI の内部も調べる。
  for (goal, need) in [
      (``Joint.bestRational, #[``Joint.chart_tensor, ``Cotangent.wedge_le, ``Cotangent.tensor_ne,
        ``Cotangent.enlarge, ``Cotangent.pins, ``Cotangent.price_eq, ``Joint.penaltyTest,
        ``measuredLimit, ``Switching.rational, ``Adelic.construct, ``Distribution.Mass.measure, ``Bounded.gamma_limit]),
      (``truncated_height_inequality, #[``shortJacobian, ``Descent.tame_jacobian, ``Descent.short_basis,
        ``Descent.stage_jacobian, ``Short.rational, ``MovingLine.uniform, ``MovingLine.cancelled,
        ``measuredLimit, ``Adelic.construct, ``Distribution.Mass.measure, ``Bounded.gamma_limit,
        ``Adelic.System.embed_log, ``Adelic.System.sectionMap, ``Adelic.System.lift,
        ``Adelic.System.Represents.add, ``Adelic.System.Represents.mul, ``Bounded.ext_restricted,
        ``Bounded.evaluate, ``Bounded.specialize, ``Bounded.evalComp_apply,
        ``Switching.rational, ``Switching.generic, ``Avoid.transcendental, ``CRT.padic_bound,
        ``Model.closed, ``Model.projective_of_jacobian, ``Model.bound_atlas, ``Model.bound_of_generic, ``Model.countersequence, ``generic_neighbourhoods,
        ``Model.atlas_formula, ``Model.local_estimate, ``Joint.bestIntegral, ``Model.frame_limit,
        ``Model.weil_limit, ``Model.boundary_formula, ``Distribution.Layer.automatic,
        ``Adelic.System.discriminant, ``Different.bounded]),
      (``LogFibre.theoremA, #[``LogFibre.projective, ``LogFibre.asymptotic,
        ``LogFibre.short_tangent, ``LogFibre.determinant_height, ``LogFibre.moving,
        ``LogFibre.operator_bound, ``LogFibre.detectedCount_le,
        ``Model.bound_of_generic, ``Model.properBound, ``Model.closed, ``Model.countersequence,
        ``of_algebraic_points, ``Descent.short_basis, ``MovingLine.uniform, ``Short.rational,
        ``measuredLimit, ``Adelic.construct, ``Bounded.gamma_limit, ``Switching.rational, ``CRT.padic_bound]),
      (``BoundaryModel.spectral_formula, #[``BoundaryModel.count_limit, ``BoundaryModel.compare,
        ``Model.formula, ``Model.upper, ``Model.normalize_error, ``Model.properBound,
        ``Model.atlas_formula, ``Adelic.System.discriminant, ``Model.boundary_formula, ``shortJacobian]),
      (``BoundaryModel.vertical_limsup, #[``BoundaryModel.asymptotic, ``BoundaryModel.count_le,
        ``Model.upper, ``Model.properBound, ``Model.atlas_formula, ``shortJacobian]),
      (``BoundaryModel.main, #[``BoundaryModel.count_le, ``BoundaryModel.compare, ``BoundaryModel.finite_extra,
        ``BoundaryModel.hit_of_closure, ``truncated_height_inequality, ``shortJacobian, ``Model.atlas_formula]),
      (``BoundaryModel.metrized, #[``BoundaryModel.exact_formula, ``BoundaryModel.extended,
        ``BoundaryModel.main, ``Tower.relative_bounds]),
      (``BoundaryModel.extended, #[``BoundaryModel.main, ``BoundaryModel.hit_along,
        ``BoundaryModel.extension, ``Tower.relative_bounds, ``Tower.relative_disc]),
      (``BoundaryModel.unchanged, #[``BoundaryModel.hit_along, ``Tower.count_eq_iff]),
      (``BoundaryModel.prescribed, #[``BoundaryModel.compare, ``BoundaryModel.finite_value,
        ``prescribed_constant, ``escape_alg, ``truncated_height_inequality]),
      (``Tower.project_sections, #[``Tower.indices, ``Tower.push_cutoff, ``Tower.push,
        ``Tower.step_map, ``Distribution.density_ext, ``Joint.Test.truncated, ``Joint.logMaxTest]),
      (``Tower.fixed_limit, #[``Tower.count_limit, ``Tower.fixed_compositum, ``Tower.exists_integer,
        ``Tower.count_plus_disc, ``Tower.relative_disc, ``LinearSystem.count_lim]),
      (``Tower.moving_quadratic, #[``Tower.quadratic_e, ``Tower.atPrime_count, ``Tower.relative_bounds,
        ``Tower.step_loss, ``Tower.relative_disc]),
      (``Constants.compositum, #[``Constants.basis, ``Constants.coefficient_mem, ``Constants.trace_mem,
        ``Constants.combination, ``Intrinsic.extend_mk]),
      (``PrimeExample.different_groups, #[``PrimeExample.same_heights, ``PrimeExample.atom,
        ``LineDegree.cyclic, ``Distribution.graph_patch, ``Distribution.Layer.graph_mass,
        ``Adelic.System.graph_log, ``Adelic.System.graph_gap, ``Bounded.gamma_limit,
        ``Bounded.Mesh.dense, ``Bounded.Mesh.discrete]),
      (``Locus.over_small, #[``Locus.image, ``Sequences.small_relativelyClosed]),
      (``Locus.over_rat, #[``Locus.image, ``Sequences.rat_relativelyClosed]),
      (``Locus.common_chart, #[``Global.represented]),
      (``PrimeExample.no_recovery, #[``PrimeExample.same_heights, ``PrimeExample.embed,
        ``LineDegree.degree_formula, ``LineDegree.primitive_max, ``LineDegree.unit_ideal,
        ``LineDegree.primitive, ``PrimeExample.count_power, ``Marked.incidence,
        ``Marked.radical_eq, ``Adelic.jointSpace]),
      (``MovingExample.counterexample, #[``MovingExample.fields, ``MovingExample.relation,
        ``Sequences.small_relativelyClosed, ``Sequences.rat_relativelyClosed,
        ``MovingExample.count_le, ``MovingExample.contacts, ``MovingExample.heights]),
      (``Marked.excess_on_fibre, #[``Marked.realize_marks, ``Marked.excess_integral, ``Marked.row_integral,
        ``Marked.density_formula, ``Marked.contact_depth, ``Marked.row_limit, ``Marked.once_integral,
        ``Marked.contact_limit, ``Adelic.System.spacing_limit, ``Bounded.gamma_limit]),
      (``TensorGeometry.matrix_price, #[``TensorGeometry.three_wires,
        ``ExtendedRiemannHypothesis.Price.val_wire]),
      (``TensorGeometry.entropy_bound, #[``TensorGeometry.error_matrix, ``TensorGeometry.act_le,
        ``TensorGeometry.heightPrice_formula, ``ABC.HeightPrice.exists_price, ``TensorGeometry.approximation,
        ``TensorGeometry.optimize, ``TensorGeometry.sample_le, ``TensorGeometry.comparison,
        ``TensorGeometry.good_sample, ``Transcendence.Arith.Place.product_formula]),
      (``Marked.P1, #[``Marked.prepare, ``Marked.regular_of_independent, ``Marked.deficit_limit,
        ``Marked.balance, ``Marked.total_row, ``Marked.row_sum, ``Marked.arch_contact, ``Marked.realize_marks,
        ``Marked.excess_integral, ``Marked.contact_depth, ``Marked.Rounding.transfer,
        ``Marked.Rounding.coprime, ``Marked.Rounding.divides, ``Marked.Rounding.budget,
        ``Marked.Rounding.loss, ``Marked.Rounding.bound, ``Marked.Pairs.rescale, ``Marked.Pairs.pull_small,
        ``Marked.Pairs.bezout, ``Marked.Pairs.scaled_independent, ``Marked.Pairs.Frame.evaluate,
        ``Avoid.scalars, ``Avoid.family, ``Avoid.independent, ``Avoid.diagonal, ``Bounded.gamma_limit]),
      (``Marked.joint_by_preparation, #[``Marked.P1, ``Marked.prepare, ``Marked.deficit_limit,
        ``Marked.excess_integral, ``Marked.Rounding.transfer, ``Avoid.scalars, ``Marked.Pairs.rescale,
        ``Marked.Preparation.Valid.gain_nonpos, ``Marked.Pairs.Frame.complete, ``Marked.Pairs.Frame.first,
        ``Marked.Pairs.Frame.pull_coprime, ``Marked.Pairs.Frame.det_blocks, ``Marked.IntegerGain.only_one,
        ``Marked.IntegerGain.finite_gain, ``Marked.IntegerGain.divisible, ``Marked.IntegerGain.charge_le,
        ``Marked.IntegerGain.linear_bound, ``Marked.IntegerGain.obstruction, ``Marked.IntegerGain.transfer,
        ``Marked.IntegerGain.relative_linear, ``Charts.jacobian, ``Joint.bestRational,
        ``Switching.rational, ``LinearForms.jointRadicalBound, ``Bounded.gamma_limit]),
      (``Marked.PLine.joint_projective, #[``Marked.joint, ``Marked.PLine.hit_iff,
        ``Marked.incidence, ``Marked.radical_eq, ``Marked.PLine.distinct, ``Global.number_limit]),
      (``Marked.joint_on_fibre, #[``Marked.joint, ``Marked.JointBound.window, ``Marked.unionIntegral,
        ``Joint.numberHeight, ``Adelic.System.spacing_limit, ``Distribution.Window.measure_limit,
        ``Marked.contact_measure, ``Marked.contact_limit, ``Distribution.Window.withDensity,
        ``Distribution.Layer.weighted_limit, ``Distribution.Layer.automatic]),
      (``Marked.separated_limit, #[``Marked.separated_envelope, ``Marked.SplitFibre.numerator,
        ``Marked.SplitFibre.reduced, ``Marked.SplitFibre.dlog_fraction, ``Marked.nonsplit,
        ``Marked.integralBound, ``Charts.charge_limit, ``Charts.max_limit, ``Charts.outside]),
      (``Marked.nonsplit_limit, #[``Marked.nonsplit, ``Marked.remove_extra, ``Marked.split_bound,
        ``Marked.integralBound, ``Marked.ramification, ``Marked.split_fibre, ``Marked.SplitFibre.divides,
        ``Marked.polynomial_basis, ``Marked.split_contact, ``Marked.meets_iff, ``Marked.total_support,
        ``Joint.countIntegral]),
      (``Marked.joint, #[``Joint.bestRational, ``Joint.chartIntegral, ``Marked.determinant,
        ``Marked.unionIntegral, ``Marked.atlas_le]),
      (``Moving.dominant, #[``Moving.nonzero, ``Moving.test_iff, ``Moving.cleared_apply, ``Moving.cleared_ne,
        ``Moving.SmallPoly.mul, ``Moving.SmallPoly.prod, ``Moving.SmallPoly.sum, ``Relations.small_equation,
        ``Relations.failure_filter, ``Relations.NoRelation.rational]),
      (``Subsequence.extract_field, #[``Subsequence.extract, ``Subsequence.stabilize,
        ``Subsequence.Drops.equation, ``Subsequence.Stable.realize, ``Subsequence.Stable.domain,
        ``Subsequence.independent, ``Subsequence.Equation.dependent, ``Subsequence.light_closure,
        ``Sequences.root_estimate, ``Subsequence.fieldData]),
      (``Subsequence.FieldData.independent_iff, #[``Subsequence.with_parameters,
        ``Subsequence.drops_on_subsequence, ``Subsequence.FieldData.thin, ``Subsequence.stabilize,
        ``Subsequence.independent, ``Subsequence.Equation.dependent, ``Subsequence.independent_over]),
      (``Subsequence.FieldData.constants_iff, #[``Subsequence.FieldData.refinement,
        ``Subsequence.FieldData.independent_iff, ``Relations.independent_of_test, ``Subsequence.refineGerm]),
      (``Subsequence.function_field, #[``Subsequence.ordinaryMap, ``Subsequence.extract_field,
        ``Subsequence.FieldData.independent_iff,
        ``Subsequence.FieldData.small_iff, ``Subsequence.inv_rep,
        ``ArithmeticJacobian.Bridge.eval_mul, ``ArithmeticJacobian.Bridge.eval_add]),
      (``Subsequence.rational_subsequence, #[``Subsequence.generic_closed, ``geom_integral_of_dense,
        ``exists_closed_subvar, ``Filter.extraction_of_frequently_atTop]),
      (``Subsequence.diagonal, #[``CompactSpace.tendsto_subseq, ``Filter.extraction_of_frequently_atTop]),
      (``Subsequence.extension, #[``Subsequence.extension_basis, ``Subsequence.monic_root]),
      (``Adelic.System.sectionSpectrum, #[``Bounded.sectionHomeomorph,
        ``Bounded.point_surjective, ``Bounded.point_idemp]),
      (``Adelic.System.section_limit, #[``Bounded.norm_max, ``Bounded.norm_le_of_eval,
        ``Bounded.eval_le, ``Distribution.uniform]),
      (``Adelic.jointWindows, #[``Adelic.jointSpace, ``Distribution.Layer.automatic,
        ``Distribution.Window.withDensity, ``Distribution.Layer.weighted_limit, ``Distribution.density_ext]),
      (``Projective.homogeneous_cutoff, #[``Projective.homogeneous_test,
        ``Projective.cutoff_test, ``Projective.meet_iff, ``Projective.reduction_iff,
        ``Joint.Test.truncated, ``Joint.gap_limit]),
      (``Projective.SameLocus.discrepancy, #[``Projective.SameLocus.ae,
        ``Projective.difference, ``Projective.reduce_all, ``Projective.homogeneous_test,
        ``Joint.Test.cut_eq, ``LinearSystem.ae_scalars]),
      (``Adelic.System.cutoff_change, #[``Distribution.Layer.same_measure,
        ``Distribution.Layer.measure_change, ``Distribution.Layer.rescale, ``Distribution.density_ext,
        ``Distribution.Layer.weighted_limit, ``Joint.Test.truncated, ``Joint.gap_limit]),
      (``Distribution.Mass.ac_iff_tail, #[``Distribution.Mass.escape_criterion,
        ``Distribution.Mass.recover, ``Distribution.Mass.tail_limit, ``Distribution.escape_inter]),
      (``Distribution.Mass.recover, #[``Distribution.exponential_limit, ``Distribution.density_ext,
        ``Distribution.Mass.limit]),
      (``CRT.switching, #[``CRT.transcendental, ``CRT.candidates, ``CRT.finite_cost,
        ``CRT.progression, ``CRT.moduli, ``CRT.padic_bound, ``Avoid.transcendental,
        ``CRT.Fits.finite, ``CRT.Fits.infinite, ``CRT.Fits.comparison]),
      (``Switching.rational, #[``Switching.generated, ``Switching.canSwitch, ``Switching.interpolate,
        ``Switching.generic, ``Switching.parameters, ``Switching.avoid_countable, ``Avoid.transcendental,
        ``CRT.precision_candidates, ``CRT.progression, ``CRT.moduli, ``CRT.padic_bound,
        ``Switch.Stage.generatedJacobianBound, ``Switch.separatedJacobianBound]),
      (``CRT.sequential, #[``Avoid.append,``CRT.candidates, ``CRT.moduli]),
      (``Bonus.Valid.bonus, #[``Bonus.Pays.cover, ``Bonus.finite_bonus, ``Bonus.exceptions,
        ``Bonus.step_le, ``Bonus.Valid.pullback, ``Bonus.Lower.jacobian, ``Bonus.compose]),
      (``Bonus.interpolate, #[``Bonus.monic, ``Bonus.similarity, ``Bonus.Change.valid,
        ``Bonus.Change.split_ends, ``Bonus.blend_ends, ``Bonus.parameter, ``Bonus.gain,
        ``Switch.Critical.exists_monic_lower_degree]),
      (``Charts.jacobian, #[``Charts.finite_coefficients, ``Charts.relative_square, ``Charts.selection,
        ``Charts.jacobian_limit, ``Charts.finite_domination, ``Charts.dominate,
        ``Adelic.Extension.specialize, ``Bounded.algebraic_embed, ``Charts.relative_bound,
        ``Marked.mixed_det, ``Joint.bestRational]),
      (``Bonus.Lower.generated, #[``Bonus.Word.monic, ``Bonus.Word.shear, ``Bonus.Word.scale,
        ``Bonus.Word.basis, ``Bonus.Generator.det]),
      (``Charts.uniform_domination, #[``Charts.valuative, ``Charts.relative_span, ``Bonus.word_at,
        ``Bonus.Eliminate.capture, ``Bonus.Eliminate.tower, ``Bonus.Word.shear, ``Bonus.Word.monic]),
      (``Intrinsic.reduced_section, #[``Intrinsic.cartier,``Intrinsic.sections_effective,
        ``Intrinsic.frame_iff, ``Intrinsic.realize, ``Intrinsic.finite_pattern,
        ``Joint.Test.support_mono, ``Joint.Test.cut_eq, ``Bounded.gamma_limit]),
      (``Coefficients.rational, #[``Coefficients.comparison, ``Coefficients.dcoeff,
        ``Coefficients.jacobian, ``Coefficients.coefficient_basis, ``Coefficients.mixed_det,
        ``Coefficients.monomial_mem, ``Charts.relative_square, ``Intrinsic.section_nonneg, ``Intrinsic.pull,
        ``Intrinsic.closed_pullback, ``SmallField.logarithmic]),
      (``Intrinsic.rational_limsup, #[``Intrinsic.rational_limits, ``Intrinsic.generic_point,
        ``Intrinsic.line_limit, ``Intrinsic.reduced_limit, ``Intrinsic.normalize, ``Intrinsic.count_comparison,
        ``Intrinsic.local_agreement, ``Model.units_at_center, ``Model.growth_of_big, ``Intrinsic.equations,
        ``Intrinsic.count_limit, ``IsWeil.projective, ``SmallField.rational_base, ``Joint.bestRational]),
      (``SmallField.rational_base, #[``SmallField.logarithmic, ``Intrinsic.lineHeight_eq,
        ``Intrinsic.difference, ``Intrinsic.same_support, ``SmallField.projective, ``SmallField.rational, ``SmallField.snc_cover,
        ``SmallField.generated, ``SmallField.bound, ``SmallField.frame_le, ``SmallField.finite_tests,
        ``SmallField.descend_cover, ``Charts.relative_bound, ``Marked.mixed_det, ``Joint.bestRational]),
      (``Cotangent.coherent_components, #[``Cotangent.coherent_bound, ``Coherent.det_exists,
        ``Coherent.exterior_fp, ``Coherent.dual_fp, ``Coherent.dual_free, ``Coherent.IsDet.inclusion,
        ``Coherent.generator, ``Cotangent.supported, ``Cotangent.branches_maximal,
        ``Cotangent.mapped_bound, ``Cotangent.slope, ``Cotangent.component_sum,
        ``Cotangent.components, ``Cotangent.baseChange_iff, ``Cotangent.branches_iff,
        ``Intrinsic.component_bound]),
      (``Cotangent.line_components, #[``Cotangent.line_bound, ``Cotangent.component_sum]),
      (``Cotangent.branches_iff_pole, #[``Cotangent.branches_iff, ``Cotangent.remove_factors]),
      (``LogFibre.chart_operator, #[``LogFibre.lift_center, ``LogFibre.chart_uniform,
        ``LogFibre.Presentation.near, ``LogFibre.near_size]),
      (``LogFibre.Presentation.exterior_eq, #[``LogFibre.Presentation.products_peak,
        ``LogFibre.Presentation.wedgeValue]),
      (``LogFibre.determinant_height, #[``LogFibre.height_wedge, ``LogFibre.sum_wedge,
        ``LogFibre.minors_generate, ``LogFibre.minors_regular, ``LogFibre.minor_eval, ``LogFibre.plucker_eval]),
      (``LogFibre.good_dual, #[``LogFibre.operator_bound, ``LogFibre.controlled,
        ``LogFibre.near_size, ``LogFibre.dual_bound, ``LogFibre.forms_bound]),
      (``Cotangent.residue_bound, #[``Cotangent.Residues.regular, ``Cotangent.remove_poles,
        ``Cotangent.ZeroResidue.vanish, ``Cotangent.slope]),
      (``Cotangent.line_bound, #[``Cotangent.mapped_bound, ``Cotangent.line_map, ``LogFibre.line_frame]),
      (``Cotangent.geometric_bound, #[``Cotangent.DetInclusion.regular, ``Cotangent.LogStalk.exterior,
        ``Cotangent.ResiduesSupportedOn.stalk, ``LogFibre.identify, ``LogFibre.toGeneric_dlog,
        ``Cotangent.InDet.coord, ``Cotangent.InDet.integral, ``Cotangent.LogStalk.frame,
        ``Cotangent.remove_factors, ``Cotangent.slope,
        ``Cotangent.integral, ``Cotangent.centre, ``Cotangent.wedge_le, ``Cotangent.tensor_ne,
        ``Cotangent.enlarge, ``Cotangent.pins, ``Cotangent.price_eq, ``measuredLimit,
        ``Bounded.gamma_limit, ``Stage.change_total, ``Intrinsic.component_bound,
        ``Intrinsic.finite_union, ``Intrinsic.equations]),
      (``MovingLine.uniform, #[``MovingLine.compare, ``MovingLine.back_bound, ``MovingLine.inverse,
        ``MovingLine.bounded, ``MovingLine.integral, ``MovingLine.bound_at, ``MovingLine.chart_eval,
        ``MovingLine.detected, ``MovingLine.stable_order, ``MovingLine.exact_multiple,
        ``MovingLine.cancelled, ``MovingLine.discrete_lt, ``MovingLine.form_ne,
        ``Cotangent.enlarge_with, ``Cotangent.pins, ``measuredLimit]),
      (``Short.sequence, #[``Short.slow, ``Short.rational, ``Short.stage, ``Short.transfer,
        ``Short.minimum, ``Short.dual_constraints, ``Short.test_dual, ``Short.rational_dual,
        ``Short.clearing_away, ``MovingLine.uniform, ``MovingLine.cancelled]),
      (``Descent.short_basis, #[``Descent.rational_base, ``Descent.algebraic, ``Descent.full_rank,
        ``Descent.specialize_rank, ``Descent.specialize_dlog, ``Descent.descend_family,
        ``Descent.select_vectors, ``Descent.raw_short, ``Descent.at_stage, ``Descent.push,
        ``Descent.pair_mod, ``Descent.clear_integral, ``Descent.uniform_reduction, ``Tame.relation,
        ``Tame.evaluate, ``Tame.eliminate, ``Tame.extension, ``Tame.unique, ``Tame.refine_fields,
        ``Tame.generates, ``Tame.digit, ``Tame.make_derivation, ``Tame.rat_value,
        ``Descent.bound_rows, ``Descent.maximal, ``Descent.expansions, ``Descent.finite_cover,
        ``Short.rational, ``Short.slow, ``MovingLine.uniform]),
      (``Distribution.PrimeWindow.density, #[``Distribution.PrimeWindow.padded_eq,
        ``Distribution.Mass.stone_restrict, ``Distribution.Mass.stone_limit,
        ``Distribution.Mass.restrict, ``Distribution.Window.withDensity,
        ``Distribution.Mass.measure]),
      (``LogFibre.unique_class, #[``LogFibre.euler_at, ``LogFibre.IsEuler.unique,
        ``LogFibre.EulerClass.unique, ``LogFibre.reduce_eq_iff, ``LogFibre.norm_smul]),
      (``LogFibre.short_iff, #[``LogFibre.congruence_iff, ``LogFibre.reduce_smul, ``LogFibre.reduce_eq_iff]),
      (``LogFibre.EulerClass.ordinary_zero, #[``LogFibre.EulerClass.vanishes_iff,
        ``LogFibre.EulerClass.orders, ``LogFibre.EulerLift.reduction, ``Tame.reduction, ``Tame.small]),
      (``LogFibre.exists_system, #[``LogFibre.exists_metrics, ``Coherent.dual_fp]),
      (``LogFibre.weighted_residues, #[``LogFibre.EulerClass.orders, ``LogFibre.detects_iff,
        ``LogFibre.visible_line, ``LogFibre.EulerLift.reduction, ``Tame.small]),
      (``LogFibre.asymptotic, #[``LogFibre.exists_system, ``LogFibre.moving, ``LogFibre.pole,
        ``LogFibre.Subbundle.exists_plucker, ``LogFibre.detectedCount_le, ``LogFibre.determinant_height,
        ``LogFibre.operator_bound, ``LogFibre.short_tangent, ``Descent.short_basis, ``ArithmeticJacobian.ram_sum_le]),
      (``LogFibre.rational_lines, #[``LogFibre.moving, ``LogFibre.lineHeight_mk, ``LogFibre.sum_wedge,
        ``LogFibre.lineDetects_mk, ``LogFibre.visible_line, ``LogFibre.short_tangent]),
      (``LogFibre.tautological, #[``LogFibre.determinant_height, ``LogFibre.lineHeight_mk,
        ``LogFibre.Subbundle.restrict_span, ``LogFibre.Subbundle.plucker_ne, ``LogFibre.Subbundle.norm_eq]),
      (``LogFibre.movingHeight, #[``LogFibre.moving, ``LogFibre.pole, ``LogFibre.detects_iff,
        ``LogFibre.Subbundle.restrict_span, ``LogFibre.Subbundle.project_form, ``LogFibre.Subbundle.plucker_ne,
        ``LogFibre.Subbundle.norm_eq, ``LogFibre.determinant_height, ``LogFibre.operator_bound,
        ``LogFibre.short_tangent, ``LogFibre.EulerLift.reduction, ``ArithmeticJacobian.ram_sum_le]),
      (``LogFibre.short_tangent, #[``LogFibre.frame_cover, ``LogFibre.short_in_cover, ``LogFibre.short,
        ``LogFibre.evaluate, ``LogFibre.spread_frame, ``LogFibre.identify, ``LogFibre.lift_stage,
        ``LogFibre.residue_le, ``LogFibre.norm_comparison, ``LogFibre.near_size, ``LogFibre.near_good,
        ``LogFibre.euler_at, ``LogFibre.transitions, ``LogFibre.change, ``Descent.uniform_relation,
        ``Descent.short_basis, ``Model.growth_of_big]),
      (``shortJacobian, #[``Descent.tame_jacobian, ``Descent.short_basis, ``Descent.det_eval,
        ``Descent.stage_jacobian, ``Descent.factor, ``Descent.det_finite, ``Descent.det_infinite,
        ``Descent.sum_det, ``Tame.reduction, ``ArithmeticJacobian.ram_sum_le]),
      (``Adelic.final_formula, #[``Adelic.construct, ``Projective.cutoff_formula,
        ``Adelic.System.discriminant, ``Different.bounded, ``Bounded.gamma_limit])] do
    let mut seen : Std.HashSet Name := {}
    let mut todo := [goal]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if !own.contains n then
        if goal != ``Marked.P1 && goal != ``Marked.joint_by_preparation then continue
        let some idx := env.getModuleIdxFor? n | continue
        unless (`OAI).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      let some ci := env.find? n | throwError "未知の宣言 {n}"
      if let some e := ci.value? true then
        for c in e.getUsedConstants do todo := c :: todo
    -- 他の実装の終点を呼び出していないことも、こちらからの参照について検査する。
    for n in #[``ArithmeticJacobian.Bridge.closedPointBound_of_jacobian,
        ``ArithmeticJacobian.Bridge.bound_nc, ``ArithmeticJacobian.Bridge.bound_snc,
        ``ArithmeticJacobian.Bridge.bound_of_atlas, ``ArithmeticJacobian.Bridge.upper,
        ``ArithmeticLimit.construct, ``arithLimitTheorem, ``Switch.Stage.canSwitch,
        ``Switch.Stage.generic_parameter, ``Switch.Stage.exists_state_interpolation] do
      if seen.contains n then throwError "{goal} から既存の終点 {n} を参照"
    if #[``BoundaryModel.spectral_formula, ``BoundaryModel.vertical_limsup].contains goal then
      for n in #[``truncated_height_inequality, ``BoundaryModel.main, ``Model.closed, ``algebraicPointBound] do
        if seen.contains n then throwError "代数点の極限 {goal} が主定理 {n} を参照"
    if #[``Marked.nonsplit_limit, ``Marked.separated_limit].contains goal then
      for n in #[``Charts.jacobian, ``Charts.jacobian_limit, ``Charts.selection,
          ``Charts.relative_bound, ``Joint.bestIntegral, ``shortJacobian, ``Model.closed] do
        if seen.contains n then throwError "標点の引き戻し {goal} が一般の選択評価等 {n} を参照"
    if #[``Marked.excess_on_fibre, ``Marked.P1].contains goal then
      for n in #[``Marked.joint, ``Marked.integralBound, ``Joint.bestRational, ``Switching.rational,
          ``LinearForms.jointRadicalBound, ``LinearForms.uniformFormsBound, ``shortJacobian,
          ``Model.closed, ``truncated_height_inequality] do
        if seen.contains n then throwError "余剰の計算 {goal} が同時計数以降の {n} を参照"
    if goal == ``Marked.joint_by_preparation then
      for n in #[``Marked.joint, ``Marked.fromField, ``Marked.fromSubfield, ``Marked.integralBound,
          ``Marked.joint_on_fibre, ``Marked.determinant, ``Joint.chartIntegral, ``Marked.finiteCriterion] do
        if seen.contains n then throwError "(P1) 経由の同時計数が最初の証明 {n} を参照"
    if #[``Joint.bestRational, ``Marked.joint, ``Marked.joint_by_preparation, ``Charts.jacobian, ``Coefficients.rational,
        ``SmallField.rational_base, ``Intrinsic.rational_limsup].contains goal then
      for n in #[``Joint.bestIntegral, ``shortJacobian, ``Descent.short_basis, ``Model.closed] do
        if seen.contains n then throwError "有理点での {goal} が有界次数の {n} を参照"
    if #[``LogFibre.asymptotic, ``LogFibre.movingHeight, ``LogFibre.rational_lines].contains goal then
      for n in #[``shortJacobian, ``Model.atlas_formula, ``Model.closed, ``truncated_height_inequality] do
        if seen.contains n then throwError "接空間からの {goal} が別経路の {n} を参照"
    if #[``Subsequence.extract_field, ``Subsequence.extension, ``CRT.sequential,
        ``Subsequence.FieldData.independent_iff,
        ``Subsequence.rational_subsequence, ``Subsequence.diagonal, ``Subsequence.function_field,
        ``Moving.dominant].contains goal then
      for n in seen do
        if (`Ultrafilter).isPrefixOf n || (`OAI.NumberTheory.Vojta.Geometry.Ultrafield).isPrefixOf n then
          throwError "通常の列の証明 {goal} が {n} を参照"
    let missing := need.filter (!seen.contains ·)
    unless missing.isEmpty do throwError "{goal} の依存先に {missing} が見つからない"
    logInfo m!"✓ {goal} の証明項から {need.size} 件の指定した依存先まで到達"


-- 主定理では OAI 側の証明項もたどる。Mathlib と Lean 内部の展開は不要。
set_option maxHeartbeats 19000000 in
run_cmd do
  let env ← getEnv
  for (goal,need,ban) in #[
      (``truncated_height_inequality,
        #[``shortJacobian, ``Model.atlas_formula, ``chartGeneratorThm],
        #[``LogFibre.theoremA, ``LogFibre.asymptotic]),
      (``LogFibre.theoremA,
        #[``LogFibre.short_tangent, ``LogFibre.determinant_height, ``LogFibre.asymptotic],
        #[``truncated_height_inequality, ``shortJacobian, ``Model.atlas_formula,
          ``Model.bound_atlas, ``Joint.bestIntegral])] do
    let kind := if goal == ``LogFibre.theoremA then "接空間" else "積分公式"
    let mut seen : Std.HashSet Name := {}
    let mut todo := [goal]
    let mut inputs : Nat := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let md := env.header.moduleNames[idx.toNat]!
      unless (`VojtaGVF).isPrefixOf md || (`OAI).isPrefixOf md do continue
      let some ci := env.find? n | throwError "依存先が見つからない {n}"
      if let some e := ci.value? true then
        if ci.isTheorem && (`OAI).isPrefixOf md then inputs := inputs + 1
        for c in e.getUsedConstants do todo := c :: todo
      else if ci.isTheorem then
        throwError "証明項の読み出しに失敗 {n}"
    for n in ban ++ #[``Joint.bestRational, ``Marked.joint,
        ``ArithmeticJacobian.Bridge.closedPointBound_of_jacobian,
        ``ArithmeticJacobian.Bridge.bound_nc, ``ArithmeticJacobian.Bridge.bound_snc,
        ``ArithmeticJacobian.Bridge.bound_of_atlas, ``ArithmeticJacobian.Bridge.upper,
        ``ArithmeticLimit.construct, ``arithLimitTheorem, ``Switch.Stage.canSwitch,
          ``Switch.Stage.generic_parameter, ``Switch.Stage.exists_state_interpolation] do
      if seen.contains n then throwError "主定理から別経路の終点 {n} を参照"
    for n in need ++ #[``Descent.short_basis, ``measuredLimit, ``Bounded.gamma_limit,
        ``Switching.rational, ``Switching.canSwitch, ``Switching.generic, ``CRT.progression,
        ``Avoid.transcendental, ``Switch.interpolation_one, ``Switch.interpolation_monic,
        ``Switch.Stage.exists_admissible_extension, ``Switch.Stage.generatedJacobianBound,
        ``Switch.separatedJacobianBound, ``Switch.valuativeDomination,
        ``LinearForms.jointRadicalBound, ``LinearForms.uniformFormsBound,
        ``LinearForms.JetCount.wittPolynomialBound, ``LinearForms.ProbePlan.savingsBound,
        ``LinearForms.Encoding.constantJetBound, ``LinearForms.Central.shiftBound,
        ``LinearForms.FiniteObstruction.listObstruction, ``LinearForms.HorizontalPacket.robustPacketExistence,
        ``LinearForms.TransportPrice.markedTensorBound, ``LinearForms.TransportPrice.noTransport,
        ``ABC.Polar.signs, ``ABC.Polar.polar, ``ABC.Transport.boxTheorems,
        ``ABC.Transport.Expansion.proved, ``ABC.HeightPrice.exists_price,
        ``ExtendedRiemannHypothesis.Price.Height.heightObstruction,
        ``ExtendedRiemannHypothesis.Envelope.thermalize,
        ``heightSpec, ``countSpec, ``canonicalSpec,
        ``Transcendence.Arith.TransferLaws.real, ``InvariantTheory.tensorPrinciple,
        ``dlogIsometry, ``tensorBound] do
      unless seen.contains n do throwError "主定理の証明から {n} への依存が確認できない"
    logInfo m!"✓ 主定理（{kind}）から OAI の定理 {inputs} 件（補助宣言を含む）を追跡。補間・三標点の算術評価・有限障害・テンソルの比較まで到達"

#print Vojta.TruncatedHeightInequality
#check Statement.vojta
#check Statement.degeneration
#check Statement.joint
#print axioms Statement.vojta
#print axioms Statement.degeneration
#print axioms Statement.joint

/-! ## 再利用した算術入力とその型 -/
#print LinearForms.JointRadicalBound
#print LinearForms.jointRad
#check LinearForms.jointRadicalBound
#print LinearForms.UniformFormsBound
#check LinearForms.uniformFormsBound
#check LinearForms.JetCount.wittPolynomialBound
#check LinearForms.ProbePlan.savingsBound
#check LinearForms.FiniteObstruction.listObstruction
#check InvariantTheory.tensorPrinciple
#check dlogIsometry

/-! ## 各命題の型と定義 -/

#check generic_neighbourhoods
#check Model.countersequence
#check generic_growth
#check Global.gvf
#check Constants.basis
#check Constants.compositum
#check LineDegree.degree_formula
#print PrimeExample.profile
#print PrimeExample.count
#check PrimeExample.norm_one_large
#check PrimeExample.same_heights
#check Locus.common_chart
#check Locus.ratios
#print Locus.coord
#check Locus.equations
#check Locus.closure_range
#check Locus.function_field
#print Tower.index
#check Tower.local_mass
#print Tower.count
#check Tower.count_loss
#check Tower.count_eq_iff
#check Tower.relative_bounds
#check Tower.count_plus_disc
#check Tower.fixed_unramified
#check Tower.fixed_compositum
#print Tower.atPrime
#check Tower.moving_quadratic
#check Tower.onto
#check Tower.push_cutoff
#print Tower.locus
#check Tower.project_sections
#check Tower.count_limit
#check Tower.fixed_limit
#check Locus.image
#check Locus.over_rat
#check Locus.over_small
#check PrimeExample.no_recovery
#print Adelic.System.spacing
#print Adelic.System.values
#print PrimeExample.OnGraph
#check PrimeExample.different_groups
#check Bounded.bounded_iff
#check Bounded.spectrumHomeomorph
#check Adelic.System.spectrumFibre
#check Adelic.System.vanishing_iff
#check Adelic.System.diagonal_unit
#check Adelic.System.sectionMap
#print Adelic.System.embed
#check Adelic.System.embed_log
#check Bounded.gamma_limit
#print Bounded.SectionSpectrum
#check Bounded.sectionHomeomorph
#check Adelic.System.section_complete
#check Adelic.System.sectionSpectrum
#check Adelic.System.section_eval
#check Adelic.System.section_max
#check Adelic.System.section_limit
#print axioms Adelic.System.sectionSpectrum
#check Adelic.jointSpace
#check Distribution.Layer.weighted_limit
#check Distribution.Window.withDensity
#print Distribution.PrimeWindow.Fits
#print Distribution.PrimeWindow.cost
#check Distribution.PrimeWindow.spectrum
#check Distribution.PrimeWindow.unit_step
#check Distribution.Mass.support
#check Distribution.PrimeWindow.place_mass
#check Distribution.PrimeWindow.inclusion_eq
#check Distribution.PrimeWindow.density
#print Distribution.discount
#check Distribution.Mass.recover
#print Distribution.escapeSet
#check Distribution.Mass.escape_criterion
#check Distribution.Mass.tail_limit
#check Distribution.Mass.ac_iff_tail
#check Adelic.jointWindows
#print Distribution.Layer.part
#check Distribution.Layer.share_limit
#check Distribution.Layer.measure_change
#check Distribution.Layer.same_measure
#check Adelic.System.log_change
#check Adelic.System.gap_change
#check Adelic.System.cutoff_change
#print LinearSystem.Generated
#check LinearSystem.comparison
#print LinearSystem.SupportLe
#check LinearSystem.count_mono
#check Intrinsic.difference
#check Intrinsic.support
#check Intrinsic.ample_bound
#check Intrinsic.reduced_section
#check Intrinsic.pull_reduced
#print Projective.meet
#print Projective.primitiveCount
#print Projective.weil
#check Projective.Normalizer.primitive
#check Projective.reduction_iff
#check Projective.homogeneous_cutoff
#check Projective.continuous_weil
#check Projective.sameLocus_iff
#check Projective.SameLocus.ae
#check Projective.SameLocus.discrepancy
#check Projective.cutoff_formula
#print Marked.JointBound
#check Marked.joint
#check Marked.incidence
#check Marked.radical_eq
#check Marked.JointBound.window
#print Marked.totalHeight
#print Marked.once
#check Marked.contact_measure
#print Marked.OnFibre
#print Marked.PLine.Line
#print Marked.PLine.reduce
#print Marked.PLine.lift
#check Marked.PLine.independent
#check Marked.PLine.hit_iff
#check Marked.PLine.joint_projective
#check Marked.joint_on_fibre
#print Marked.sumDepth
#print Marked.density
#check Marked.contact_depth
#check Marked.hits_order
#print TensorGeometry.mm
#check TensorGeometry.contract
#check TensorGeometry.three_wires
#check TensorGeometry.matrix_price
#check TensorGeometry.shared_price
#check TensorGeometry.precision
#print TensorGeometry.cost
#print TensorGeometry.loss
#check TensorGeometry.sample_le
#check TensorGeometry.comparison
#print TensorGeometry.act
#print TensorGeometry.entropy
#check TensorGeometry.error_matrix
#check TensorGeometry.heightPrice_formula
#check TensorGeometry.entropy_bound
#check Marked.density_formula
#check Marked.excess_on_fibre
#check Marked.balance
#check Marked.deficit_limit
#print Marked.Rounding.Key
#check Marked.Rounding.divides
#check Marked.Rounding.bound
#check Marked.Rounding.transfer
#check Avoid.scalars
#check Marked.Pairs.rescale
#print Marked.Preparation.Valid
#print Marked.Preparation.gain
#check Marked.prepare
#check Marked.P1
#check Marked.IntegerGain.relative_linear
#check Marked.IntegerGain.finite_gain
#check Marked.IntegerGain.obstruction
#check Marked.Preparation.Valid.gain_nonpos
#check Marked.joint_by_preparation
#print MovingExample.point
#print MovingExample.marks
#check MovingExample.fields
#check MovingExample.contacts
#check MovingExample.count_le
#check MovingExample.counterexample
#print Marked.SplitFibre
#check Marked.split_fibre
#check Marked.SplitFibre.reduced
#check Marked.SplitFibre.numerator
#print Marked.degreeAt
#print Marked.divisorDepth
#print Marked.total
#print Marked.jointCount
#check Marked.split_bound
#check Marked.remove_extra
#check Marked.nonsplit
#print Marked.coeffsAt
#print Marked.valueSequence
#print Marked.meets
#print Marked.divisorRadical
#check Marked.meets_iff
#check Marked.nonsplit_limit
#check Marked.SplitFibre.dlog_fraction
#check Marked.separated_envelope
#check Marked.separated_limit
#print RootEstimate.jet
#print RootEstimate.Large
#print RootEstimate.factor
#check RootEstimate.nonarchimedean
#check RootEstimate.archimedean
#check RootEstimate.gain
#print CRT.Request
#print CRT.Fits
#check CRT.candidates
#check CRT.transcendental
#check CRT.sequential
#print CRT.shifted
#check CRT.switching
#print Bonus.At
#print Bonus.Ends
#print Bonus.Generator
#print Bonus.Interpolates
#print Bonus.Valid
#print Bonus.Word
#print Bonus.Separated
#print Bonus.Lower
#check Bonus.Generator.det
#check Bonus.Lower.generated
#print Bonus.Pays
#print Bonus.New
#check Bonus.interpolate
#check Bonus.Valid.pullback
#check Bonus.Valid.bonus
#print OAI.NumberTheory.Vojta.Unbounded.Switch.Parameter
#check Switching.generic
#check Switching.interpolate
#check Switching.canSwitch
#check Switching.generated
#print OAI.NumberTheory.Vojta.Geometry.Boundary.RationalLogJacobianBound
#check Switching.rational
#check Subsequence.generic_closed
#check Subsequence.rational_subsequence
#check Subsequence.diagonal
#check Subsequence.function_field
#check Subsequence.Stable.prime
#check Subsequence.extract
#print Subsequence.FieldData
#check Subsequence.extract_field
#check Subsequence.FieldData.small_iff
#check Subsequence.FieldData.independent_iff
#check Subsequence.FieldData.refinement
#check Subsequence.FieldData.constants_iff
#check Subsequence.extension
#check Subsequence.FieldData.extension_height
#check Moving.test_iff
#check Moving.dominant
#check Marked.finiteCriterion
#print Charts.SelectionBound
#check Charts.jacobian
#check Charts.relative_span
#check Bonus.Eliminate.capture
#check Bonus.word_at
#check Charts.valuative
#print Charts.WordChart
#check Charts.uniform_domination
#print SmallField.GeneratedBound
#check SmallField.rational
#check SmallField.logarithmic
#check SmallField.rational_base
#check Intrinsic.count_comparison
#check Intrinsic.line_limit
#check Intrinsic.reduced_limit
#check Intrinsic.rational_limits
#check Intrinsic.rational_limsup
#print Coefficients.FiniteImage
#check Coefficients.coefficient_basis
#check Coefficients.mixed_det
#check Coefficients.monomial_mem
#check Coefficients.jacobian
#check Coefficients.dcoeff
#check Coefficients.comparison
#check Coefficients.rational
#check Intrinsic.closed_pullback
#print Cotangent.ResiduesSupportedOn
#print Cotangent.InDet
#print Cotangent.DetInclusion
#check Cotangent.line_bound
#check Cotangent.geometric_bound
#print Coherent.IsDet
#print Cotangent.HasResidue
#print Cotangent.branches
#print Cotangent.Counts
#check Cotangent.branches_iff_pole
#check Cotangent.coherent_bound
#check Cotangent.coherent_components
#check Cotangent.line_components
#print LogFibre.wedgeNorm
#print LogFibre.exteriorNorm
#check LogFibre.minors_generate
#check LogFibre.determinant_height
#check LogFibre.operator_bound
#check LogFibre.dual_bound
#check LogFibre.good_dual
#print LogFibre.Presentation.Bound
#check LogFibre.Presentation.exterior_eq
#check LogFibre.Presentation.pull_eq
#check LogFibre.chart_operator
#print MovingLine.Detect
#print MovingLine.lineDegree
#print MovingLine.count
#print MovingLine.Represents
#check MovingLine.uniform
#print Short.euler
#print Short.tangent
#print Short.Vectors
#check Short.sequence
#print Tame.Symbol
#print Tame.log
#check Tame.normalized
#check Tame.unique
#check Tame.extension
#check Tame.local_formula
#check Tame.power_unit
#check Tame.reduction
#check Tame.relation
#check Descent.rational_base
#check Descent.bound_rows
#print Descent.theta
#check Descent.uniform_reduction
#print Descent.Congruences
#print Descent.Admissible
#check Descent.short_basis
#print LogFibre.Tangent
#print LogFibre.norm
#print LogFibre.Good
#print LogFibre.IsEuler
#print LogFibre.EulerLift
#print LogFibre.ShortBasis
#check LogFibre.norm_comparison
#check LogFibre.IsEuler.unique
#check LogFibre.EulerLift.reduction
#check LogFibre.exists_system
#print LogFibre.integral
#print LogFibre.TangentMod
#print LogFibre.EulerClass
#check LogFibre.unique_class
#check LogFibre.modCoordinates_bijective
#check LogFibre.EulerClass.coordinates
#check LogFibre.EulerClass.orders
#check LogFibre.EulerClass.ordinary_zero
#check LogFibre.EulerClass.unramified
#print LogFibre.ModGood
#check LogFibre.short_iff
#check LogFibre.short_tangent
#print LogFibre.Visible
#print LogFibre.Detects
#print LogFibre.detectedCount
#check LogFibre.pole
#check LogFibre.detects_iff
#check LogFibre.visible_line
#check LogFibre.normalizer
#check LogFibre.weighted_residues
#check LogFibre.moving
#print LogFibre.Subbundle.Split
#check LogFibre.Subbundle.exists_plucker
#check LogFibre.Subbundle.norm_eq
#check LogFibre.movingHeight
#print LogFibre.lineHeight
#print LogFibre.lineDetects
#check LogFibre.rational_lines
#check LogFibre.tautological
#check LogFibre.asymptotic
#check Descent.det_finite
#check Descent.tame_jacobian
#check shortJacobian
#check Adelic.final_formula
#check Joint.chart_tensor
#check Joint.bestRational
#check Joint.chartIntegral
#print Model.Formula
#check Model.snc_formula
#check Model.formula
#check Model.rational
#check Model.rational_limsup
#check truncated_height_inequality
#check LogFibre.theoremA
#check prescribed_constant
#check BoundaryModel.asymptotic_limsup
#check BoundaryModel.spectral_formula
#check BoundaryModel.vertical_limsup
#print BoundaryModel.hit
#print BoundaryModel.count
#check BoundaryModel.finite_extra
#check BoundaryModel.compare
#check BoundaryModel.change
#check BoundaryModel.main
#check BoundaryModel.hit_along
#check BoundaryModel.extension
#check BoundaryModel.unchanged
#print Vojta.HasNormalCrossings
#print Vojta.FieldOfDefinition
#print Vojta.Big
#print Vojta.Weil
#print Vojta.formula
#print Vojta.ArithmeticFacts
#check Vojta.Comparison.arithmetic
#check BoundaryModel.exists_counting
#check BoundaryModel.exists_data
#check BoundaryModel.exact_formula
#check BoundaryModel.canonical
#check BoundaryModel.metrized
#check BoundaryModel.extended
#check BoundaryModel.prescribed
#print axioms Adelic.jointWindows
#print axioms Projective.homogeneous_cutoff
#print axioms Projective.SameLocus.discrepancy
#print axioms Adelic.System.cutoff_change
#print axioms Distribution.Mass.recover
#print axioms PrimeExample.no_recovery
#print axioms PrimeExample.different_groups
#print axioms Marked.joint
#print axioms Marked.PLine.joint_projective
#print axioms Marked.joint_on_fibre
#print axioms Marked.nonsplit_limit
#print axioms Marked.separated_limit
#print axioms Tower.relative_bounds
#print axioms Tower.moving_quadratic
#print axioms Tower.project_sections
#print axioms Tower.fixed_limit
#print axioms TensorGeometry.matrix_price
#print axioms TensorGeometry.precision
#print axioms TensorGeometry.comparison
#print axioms TensorGeometry.entropy_bound
#print axioms Marked.excess_on_fibre
#print axioms Marked.balance
#print axioms Marked.P1
#print axioms Marked.Preparation.Valid.gain_nonpos
#print axioms Marked.joint_by_preparation
#print axioms MovingExample.counterexample
#print axioms Subsequence.extract_field
#print axioms Subsequence.FieldData.independent_iff
#print axioms Subsequence.FieldData.constants_iff
#print axioms Subsequence.extension
#print axioms Subsequence.rational_subsequence
#print axioms Subsequence.diagonal
#print axioms Subsequence.function_field
#print axioms CRT.switching
#print axioms Bonus.interpolate
#print axioms Bonus.Valid.bonus
#print axioms Bonus.Lower.generated
#print axioms Charts.uniform_domination
#print axioms Switching.rational
#print axioms Moving.dominant
#print axioms Marked.finiteCriterion
#print axioms Charts.jacobian
#print axioms Intrinsic.reduced_section
#print axioms SmallField.rational_base
#print axioms Intrinsic.rational_limsup
#print axioms Coefficients.dcoeff
#print axioms Coefficients.rational
#print axioms Cotangent.geometric_bound
#print axioms Cotangent.coherent_components
#print axioms Cotangent.line_components
#print axioms LogFibre.determinant_height
#print axioms LogFibre.good_dual
#print axioms LogFibre.chart_operator
#print axioms MovingLine.uniform
#print axioms Short.sequence
#print axioms Tame.relation
#print axioms Descent.short_basis
#print axioms LogFibre.short_tangent
#print axioms LogFibre.movingHeight
#print axioms LogFibre.rational_lines
#print axioms LogFibre.tautological
#print axioms LogFibre.asymptotic
#print axioms LogFibre.theoremA
#print axioms shortJacobian
#print axioms Joint.bestRational
#print axioms Adelic.final_formula
#print axioms Model.atlas_formula
#print axioms BoundaryModel.spectral_formula
#print axioms BoundaryModel.vertical_limsup
#print axioms BoundaryModel.main
#print axioms BoundaryModel.metrized
#print axioms BoundaryModel.extended
#print axioms BoundaryModel.prescribed
#print axioms truncated_height_inequality
