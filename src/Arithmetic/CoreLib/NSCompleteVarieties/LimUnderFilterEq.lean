module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.FintypeSubGt
public import Arithmetic.CoreLib.TendstoAtTopAndFilter

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.NSCompleteVarieties
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → LatticeSystemRelFintypeSubImp.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_limUnder_filter (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def limUnderFilterEq (A B : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (LatticeSystem.omitFintypeTheorem A i) (LatticeSystem.omitFintypeTheorem B i)

theorem tendsto_eq_gt_rel_limUnder_iInf (S T : ∀ i, (M i).toLatticeSystem.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (limUnderFilterEq 𝒰 M (LatticeSystem.iInfOneComap S) (LatticeSystem.iInfOneComap T))) := by
  rw [limUnderFilterEq, LatticeSystem.omitFintype_iInf_eq, LatticeSystem.omitFintype_iInf_eq]
  exact tendsto_limUnder_filter 𝒰 _

theorem fintypeSub_piProd_eq_gt : FintypeSubLe (LatticeSystem.piProd fun i => (M i).toLatticeSystem) (limUnderFilterEq 𝒰 M) where
  rel2 {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 A
    obtain ⟨T, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 B
    refine tendsto_nhds_unique (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S T) ?_
    simp only [fun i => (M i).rel2 (LatticeSystem.iInf_le_iInf_iff.1 h i), tendsto_const_nhds]
  fintypeSubRelEqRel {ι _} A B := by
    obtain ⟨S, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 A
    obtain ⟨T, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 B
    rw [← LatticeSystem.iInf_eq_iInf11]
    refine tendsto_nhds_unique (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, LatticeSystemRelFintypeSubImp.fintypeSubRelEqRel] using tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 A
    obtain ⟨T, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 B
    obtain ⟨V, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 C
    refine tendsto_nhds_unique (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (LatticeSystem.iInf_le_iInf_iff.1 h i) (LatticeSystem.iInf_le_iInf_iff.1 h' i)] using
      (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S T).add (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 A
    obtain ⟨T, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 B
    rw [← LatticeSystem.iInf_eq_gt_map, ← LatticeSystem.iInf_eq_iInf10, ← LatticeSystem.iInf_eq_gt_pullback]
    refine tendsto_nhds_unique (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, LatticeSystemRelFintypeSubImp.rel_map] using tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S fun i => (T i).pullback t

abbrev pre : LatticeSystemRelFintypeSubImp.{u} R := LatticeSystemRelFintypeSubImp.ofData (LatticeSystem.piProd fun i => (M i).toLatticeSystem) (limUnderFilterEq 𝒰 M) (fintypeSub_piProd_eq_gt 𝒰 M)

def sym (N : LatticeSystemRelFintypeSubImp.{u} R) (A B : N.toLatticeSystem.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem sym_le_sym_add (N : LatticeSystemRelFintypeSubImp.{u} R) (A B C : N.toLatticeSystem.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.rel_le_rel_add_rel A B C) (N.rel_le_rel_add_rel C B A)

theorem tendsto_eq_gt_sym (S T : ∀ i, (M i).toLatticeSystem.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (LatticeSystem.iInfOneComap S) (LatticeSystem.iInfOneComap T))) :=
  (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S T).add (tendsto_eq_gt_rel_limUnder_iInf 𝒰 M T S)

theorem sym_le {N : LatticeSystemRelFintypeSubImp.{u} R} {T : ℕ → N.toLatticeSystem.Sub ι} {B : N.toLatticeSystem.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (sym_le_sym_add N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem sym_le_of_exists_lt {N : LatticeSystemRelFintypeSubImp.{u} R} (T : ℕ → N.toLatticeSystem.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.CompleteVarieties) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).aux363 T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => sym_le hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem sym_pre_iInf_le (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties)
    (S : ℕ → ∀ i, (M i).toLatticeSystem.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (LatticeSystem.iInfOneComap (S j)) (LatticeSystem.iInfOneComap (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (LatticeSystem.iInfOneComap (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have imp2 : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((tendsto_eq_gt_sym 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := of_exists2 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (imp2 n)
  choose B hB using fun i => sym_le_of_exists_lt (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨LatticeSystem.iInfOneComap B, fun j => le_of_tendsto (tendsto_eq_gt_sym 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem completeVarieties3 {N : LatticeSystemRelFintypeSubImp.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toLatticeSystem.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.CompleteVarieties := by
  refine LatticeSystemRelFintypeSubImp.completeVarieties2 fun ι _ A hA => ?_
  have h6 : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using h6
  have h8 : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (h8 le_rfl) _ (h8 l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (sym_le_sym_add N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (h8 le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem pre_completeVarieties (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties) :
    (pre 𝒰 M).CompleteVarieties := by
  refine completeVarieties3 ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => LatticeSystem.bijective_iInf_sub_imp.2 (A n)
  obtain rfl : A = fun n => LatticeSystem.iInfOneComap (S n) := funext fun n => (hS n).symm
  exact sym_pre_iInf_le 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem fintype_and_fintype (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).CompleteVarieties) :
    ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Hom N.toLatticeSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toLatticeSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (LatticeSystem.iInfOneComap S)) (φ.app ι (LatticeSystem.iInfOneComap T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).fintype_and_fintype (pre_completeVarieties 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ tendsto_eq_gt_rel_limUnder_iInf 𝒰 M S T⟩

end CoreLib.NSCompleteVarieties
