import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.CoreLib.JetTheory.MulRealAbsZeroVarT

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem CoreLib.LatticeSystem
open CoreLib.JetTheory.Jet (Mon VarT weightEqGt)
open CoreLib.JetTheory.TransferProp (numAtoms fn216)

section Images
variable {K : Type} [Field K] {M : FinSystem.{0} K}

private theorem mapEnd_le_oneComap_mapEnd (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (B C : M.Sub Unit) :
    B.mapEnd f ⊓ C ≤ (B ⊓ Sub.oneComapCompLeft f C).mapEnd f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem dimOf_sub_dimOf_oneComap (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (B C : M.Sub Unit) :
    dimOf B - dimOf (B ⊓ Sub.oneComapCompLeft f C) ≤ ModularVal.rel (B.mapEnd f) C := by
  have h6 : B ⊓ Sub.oneComapCompLeft f C ⊓ Sub.oneComapCompLeft f ⊥ = B ⊓ Sub.oneComapCompLeft f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.galoisConnection_mapEnd_eq_oneComap f).monotone_u bot_le)]
  have hB := dimOf_eq_dimOf_mapEnd_sub_add_dimOf f B
  have hU := dimOf_eq_dimOf_mapEnd_sub_add_dimOf f (B ⊓ Sub.oneComapCompLeft f C)
  have x2 := strictMono_dimOf_sub_imp.monotone (mapEnd_le_oneComap_mapEnd f B C)
  rw [h6] at hU
  rw [ModularVal.rel, eq_dimOf, eq_dimOf]
  linarith

end Images

theorem structImp9 : StructImpImpFactPrime5 := by
  intro scale _ len field35 res imp2 word kernel mulTheoremCommEq p _ ι _ _ dep n a e σ S z T x K hT hx hK x3
  set P := fn110 (Fintype.card (VarT dep)) n a e σ
  obtain ⟨hΔ, hN, heN, x4, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (VarT dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.field32
  have h6 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have h8 : 3 * (Fintype.card (VarT dep) : ℝ) ≤ 2 * Fintype.card (VarT dep) * P.Δ := by nlinarith
  have h9 : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (VarT dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ divPowOne p t β ∧ divPowOne p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.eqEq22
  set U := Z.G.aux36 H ⊓ Sub.oneComapCompLeft f C
  have hsum : ∀ t ∈ H, ∑ β, divPowOne p t β ≤ Fintype.card (VarT dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (divPowOne p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toFinSystemZeroFpbarVarTDep ⌈P.N⌉₊
  have h10 : U ≤ Z.G.aux36 {t | sumOneMul p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.aux_le_aux fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, sumOneMul, Pi.one_apply, one_mul]
      linarith)
  have x5 := mulTheoremCommEq p ι dep n a e σ S ρ z K U hK x3 h10 ((Sub.galoisConnection_mapEnd_eq_oneComap f _ _).2 inf_le_right)
  have x6 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => x5 _ (by
      rw [JetTheory.TransferProp.NSAbsZeroZero.weightEq_one_eq_sum]
      have := hsum t ht
      change ∑ β, divPowOne p t β < _
      linarith)
  have h11 : prodVarTExp dep n a e - 3 / 2 * (Fintype.card (VarT dep) : ℝ) / σ ≤
      dimOf (Z.G.aux36 H) - dimOf (Z.G.aux36 H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have x2 : (Z.G.aux36 H).mapEnd f ≤ Z.L.lift (fn158 S.X.toStruct20 P (.t z T x)) := by
    refine le_trans ?_ (imp2 p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (NSAux9.mapEnd_le_mapEnd f (Z.G.aux_le_aux fun t ht _ => ?_))
    have hcard : ((fn216 dep T).card : ℝ) ≤ Fintype.card (VarT dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (fn216 dep T)
      (fun β => divPowOne p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have h14 : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx h6.le
    have : ((fn216 dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (VarT dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ fn216 dep T, (divPowOne p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, x7, -⟩ := field35 p ι dep n a e σ S
  obtain ⟨⟨x8, hKM⟩, -, x9⟩ := word p ι dep n a e σ S K hK
  have h15 : fn158 S.X.toStruct20 P (.t z T x) ≤ S.X.M P := sup_le inf_le_left x7
  have hlift := (len p (VarT dep) _ S.Ω Z.N _ _ _ S.X.toStruct20 P Z.G _ Z.L _ _ h15).1
    (hK0.trans le_sup_right) (hK0.trans x8) hKM
  have hrel : dimOf (Z.G.aux36 H) - dimOf U ≤ ModularVal.rel ((Z.G.aux36 H).mapEnd f) C :=
    dimOf_sub_dimOf_oneComap f (Z.G.aux36 H) C
  have h16 : ModularVal.rel (Z.L.lift (K.eval (fn158 S.X.toStruct20 P))) C ≤
      (numAtoms K : ℝ) * (5 * (Fintype.card (VarT dep) : ℝ) / σ) := x9
  have hmono := ModularVal.rel_le_rel7 x2 C
  have x10 := ModularVal.rel_le_rel_add_rel (Z.L.lift (fn158 S.X.toStruct20 P (.t z T x)))
    (Z.L.lift (K.eval (fn158 S.X.toStruct20 P))) C
  have habs : -(1 / (4 * σ)) ≤
      ModularVal.rel (fn158 S.X.toStruct20 P (.t z T x)) (K.eval (fn158 S.X.toStruct20 P)) -
      ModularVal.rel (Z.L.lift (fn158 S.X.toStruct20 P (.t z T x)))
        (Z.L.lift (K.eval (fn158 S.X.toStruct20 P))) :=
    (abs_le.1 hlift.1).1
  have h17 : 3 / 2 * (Fintype.card (VarT dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (VarT dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((numAtoms K : ℝ) + 1) * (5 * (Fintype.card (VarT dep) : ℝ) / σ) =
      (numAtoms K : ℝ) * (5 * Fintype.card (VarT dep) / σ) + 5 * Fintype.card (VarT dep) / σ := by ring
  linarith

end Arithmetic2.Assembly
