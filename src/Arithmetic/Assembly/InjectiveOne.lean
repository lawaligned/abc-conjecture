import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.NSAux.DimOfEqMapEndEq
import Arithmetic.CoreLib.JetTheory.MeasurableSetAndCell

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.TransferProp (Fpbar Def2 Struct20 Struct39 mulSum fn126 fn61 add2 one11 fn216)
open CoreLib.JetTheory.TransferProp.NSGroupRing (MeasurableSetAndCell measurableSet_def_abs_le mulSum_zero_eq_sum_mul_one
  mulSum_zero_single_one mulSum_single_one_single dimOf_eq sum_mul_eq_sum_mem)

section Sets
variable {B : Type}

private theorem absLe_interAbs_eq_absLe (P : Struct39) : P.absLeAddAndZero \ P.interAbsZero = P.absLeAddAndZero ∩
    ((⋃ β : B, {ω : Def2 B | P.A + P.Δ ≤ add2 ω β}) ∪ ⋃ β : B, {ω : Def2 B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [Struct39.absLeAddAndZero, Struct39.interAbsZero, Struct39.absLeAdd, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨fn94, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (fn94 β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem interAbs_set_def_subset (P : Struct39) : (P.interAbsZero : Set (Def2 B)) ⊆ P.absLeAddAndZero :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section Sec15
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ}

private theorem dimOf_eq_dimOf_and (X : Struct20 p Ω j κ) (P : Struct39) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, dimOf (g S) = dimOf S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.fn272 P) = X.fn272 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → MeasurableSetAndCell X.C g {ω | c ≤ mulSum s t ω} := fun s t c h =>
    ⟨measurableSet_def_abs_le s t c, by rw [← X.zeroEqCell, hg, X.fix z s t c h]⟩
  have v : ∀ β c, MeasurableSetAndCell X.C g {ω | c ≤ add2 ω β} := fun β c => by
    simpa only [mulSum_single_one_single] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, MeasurableSetAndCell X.C g {ω : Def2 B | c ≤ (ω β).2} := fun β c => by
    simpa only [mulSum_zero_single_one] using level 0 (Pi.single β 1) c zero_le
  have M : MeasurableSetAndCell X.C g P.absLeAddAndZero := by
    have : P.absLeAddAndZero = ⋂ β : B, ({ω : Def2 B | P.A ≤ add2 ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [Struct39.absLeAddAndZero]
    rw [this]
    exact .aux289 fun β => (v β P.A).inter2 (x β 0)
  have K : MeasurableSetAndCell X.C g (P.absLeAddAndZero \ P.interAbsZero) := by
    rw [absLe_interAbs_eq_absLe]
    exact M.inter2 ((MeasurableSetAndCell.aux138 fun β => v β _).union2 (MeasurableSetAndCell.aux138 fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem dimOf_cell_sub_dimOf (X : Struct20 p Ω j κ) (P : Struct39) {E : Set (Def2 B)}
    (hE : MeasurableSet E) :
    dimOf (X.C.cell E ⊓ X.M P) - dimOf (X.C.cell E ⊓ X.fn272 P) = (fn61 j κ).real (E ∩ P.interAbsZero) := by
  have hM := P.measurableSet_absLe_set_def2 (B := B)
  have hK := hM.diff (P.measurableSet_interAbs_set_def (B := B))
  rw [Struct20.M, Struct20.fn272, ← X.C.measurableSetImpMeasurableSet _ _ hE hM, ← X.C.measurableSetImpMeasurableSet _ _ hE hK,
    dimOf_eq X (hE.inter hM), dimOf_eq X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (interAbs_set_def_subset P))
      (hE.inter P.measurableSet_interAbs_set_def)]
  ring

private theorem dimOf_sub_dimOf_eq (X : Struct20 p Ω j κ) (P : Struct39) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    dimOf (X.Y z s t c ⊓ X.M P) - dimOf (X.Y z s t c ⊓ X.fn272 P) =
      (fn61 j κ).real ({ω | c ≤ mulSum s t ω} ∩ P.interAbsZero) := by
  obtain ⟨g, len, hg, hM, hK⟩ := dimOf_eq_dimOf_and X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.zeroEqCell]
  exact dimOf_cell_sub_dimOf X P (measurableSet_def_abs_le s t c)
end Sec15

private theorem injective_one {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fpbar p)}
    {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem').1) fun x => ?_
  calc (↑u⁻¹ : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem').1 ((u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem').1 x)
      = ((↑u⁻¹ * ↑u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem structImp10 : StructImpImpFactPrime2 := by
  intro _ shift len eqGt8 field35 p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (JetTheory.Jet.VarT dep)
  set P := fn110 b n a e σ
  obtain ⟨h6, x2, -⟩ := field35 p ι dep n a e σ S
  have hKM : S.X.fn272 P ≤ S.X.M P := h6.trans x2
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    injective_one ((shift p ι dep S.Z.toFinSystemZeroFpbarVarTDep).2 _ (hd.constantCoeffEqOne z))
  set U := fn216 dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (JetTheory.Jet.VarT dep → ℕ) :=
    {t | ∑ β ∈ U, (divPowOne p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (fn126 U) 0 c
  have hQ : (S.Z.G.aux36 H).mapEnd f ≤ S.Z.L.lift Y := by
    refine (Sub.galoisConnection_mapEnd_eq_oneComap f).l_le (S.Z.G.le245 fun t ht => (Sub.galoisConnection_mapEnd_eq_oneComap f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - divPowOne p t β) +
        ∑ β ∈ U, (divPowOne p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (divPowOne p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have h8 : S.Z.L.lift Y ≤ S.Z.L.lift (fn158 S.X.toStruct20 P (.t z T θ)) := by
    rw [← S.Z.L.liftEqLift2 Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le h6)
  simp only [Dep.eqEq22, fn158]
  refine ⟨sup_le (hQ.trans h8) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (one11 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toStruct20 P S.Z.G (divPowOne p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.fn272 P) (S.X.Alg P) (sup_le inf_le_right hKM)).1 le_sup_right h6 x2).2
  have join : Y ⊓ S.X.M P ⊔ S.X.fn272 P ⊔ S.X.Alg P = S.X.M P ⊓ Y ⊔ S.X.Alg P := by
    rw [sup_assoc, sup_eq_right.2 h6, inf_comm]
  rw [join, S.Z.L.liftEqLift2] at two
  have x3 := (S.Z.L.length Y).2
  have x4 := dimOf_sub_dimOf_eq S.X.toStruct20 P (fun β => z β.1.1) (fn126 U) 0 c
  set E' := {ω : Def2 (JetTheory.Jet.VarT dep) | c + 9 * U.card ≤ mulSum (fn126 U) 0 ω}
  have mE' : MeasurableSet E' := measurableSet_def_abs_le _ _ _
  have x5 := (S.Z.L.length (S.X.C.cell E')).1
  have x6 := dimOf_cell_sub_dimOf S.X.toStruct20 P mE'
  have h9 : ∀ ω : Def2 (JetTheory.Jet.VarT dep), mulSum (fn126 U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [mulSum_zero_eq_sum_mul_one, sum_mul_eq_sum_mem]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.aux36 H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.aux_le_aux fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, x7⟩ := ht
    have h10 : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← h9]; exact hω
    have h11 : ∀ β ∈ U, divPowOne p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (x7 β)).1
      simp only [Struct39.y] at this
      linarith
    have total := Finset.sum_le_sum h11
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (divPowOne p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have h14 : dimOf ((S.Z.G.aux36 H).mapEnd f) = dimOf (S.Z.G.aux36 H) :=
    NSAux9.dimOf_eq_mapEnd_eq inj _
  have x8 := dimOf_le_dimOf2 hsub
  have x9 := eqGt8 _ (one11 dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ mulSum (fn126 U) 0 ω} ∩ P.interAbsZero ⊆ (E' ∩ P.interAbsZero) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ mulSum (fn126 U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have h15 : c ≤ mulSum (fn126 U) 0 ω := hω
      rw [h9] at h15 deep
      exact .inr ⟨h15, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := fn61 (one11 dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have fn103 := ModularVal.rel_le_rel_add_rel (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.Alg P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.Alg P)) ((S.Z.G.aux36 H).mapEnd f ⊔ S.Z.L.lift (S.X.Alg P))
  have sup := ModularVal.rel_le_rel4 (S.Z.L.lift Y) ((S.Z.G.aux36 H).mapEnd f) (S.Z.L.lift (S.X.Alg P))
  have h16 : ModularVal.rel (S.Z.L.lift Y) ((S.Z.G.aux36 H).mapEnd f) =
      dimOf (S.Z.L.lift Y) - dimOf ((S.Z.G.aux36 H).mapEnd f) := by
    rw [ModularVal.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end Arithmetic2.Assembly
