module

public import Arithmetic.CoreLib.JetTheory.EqMapEndOne

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib.JetTheory.NSClosed
open CoreLib.ModP
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Sec49
variable {e f g : LabelledNetwork M} {A B : M.Sub Unit}

theorem mapEnd_eq (he : e * e = e) (h : A ≤ mapEndTopDef e) : A.mapEnd e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((LatticeSystem.Sub.mem_top_sub_mapEnd he).1 (h hx))
  exact le_antisymm (LatticeSystem.Sub.mapEnd_le_iff_mem.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem le_oneComap_bot_iff : A ≤ LatticeSystem.Sub.oneComapCompLeft f ⊥ ↔ A.mapEnd f = ⊥ := by
  rw [← le_bot_iff]
  exact ((LatticeSystem.Sub.galoisConnection_mapEnd_eq_oneComap f) A ⊥).symm

theorem rel_mapEnd_sub_mapEnd_le (f : LabelledNetwork M) (A B : M.Sub Unit) :
    ModularVal.rel (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ModularVal.rel A B := by
  rw [ModularVal.rel_eq_sub, ModularVal.rel_eq_sub, ← LatticeSystem.Sub.mapEnd_eq_mapEnd]
  exact FinSystem.dimOf_eq_mapEnd_sub f le_sup_right

theorem spread_mapEnd_sub_mapEnd_le (f : LabelledNetwork M) (A B : M.Sub Unit) :
    ModularVal.spread (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ModularVal.spread A B := by
  rw [ModularVal.spread_eq_rel_add, ModularVal.spread_eq_rel_add]
  exact add_le_add (rel_mapEnd_sub_mapEnd_le f A B) (rel_mapEnd_sub_mapEnd_le f B A)

theorem rel_le_spread (A B : M.Sub Unit) : ModularVal.rel A B ≤ ModularVal.spread A B := by
  rw [ModularVal.spread_eq_rel_add]
  exact le_add_of_nonneg_right (ModularVal.zero_le_rel B A)

theorem dimOf_eq_mapEnd_le (h : B.mapEnd g = ⊥) (A : M.Sub Unit) : FinSystem.dimOf (M := M) (A.mapEnd g) ≤ ModularVal.rel A B := by
  have ker := FinSystem.dimOf_le_dimOf2 (inf_le_inf_left A (le_oneComap_bot_iff.2 h))
  rw [ModularVal.rel, FinSystem.eq_dimOf, FinSystem.eq_dimOf]
  linarith [FinSystem.dimOf_eq_dimOf_mapEnd_sub_add_dimOf g A]

theorem sub_le_rel_mapEnd (he : e * e = e) (f : LabelledNetwork M) :
    FinSystem.fn262 (f - e) ≤ ModularVal.rel (mapEndTopDef f) (mapEndTopDef e) + ModularVal.rel (mapEndTopDef (1 - f)) (mapEndTopDef (1 - e)) := by
  have h6 : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by noncomm_ring
  rw [split]
  refine (FinSystem.add_le_add14 _ _).trans (add_le_add ?_ ?_)
  · rw [← dimOf_mapEnd_eq, mapEnd_mul_eq_mapEnd2]
    exact dimOf_eq_mapEnd_le (by rw [← mapEnd_mul_eq_mapEnd2, h6.one_sub_mul_self, mapEnd_eq_bot_iff]) _
  · rw [FinSystem.sub_eq6, ← dimOf_mapEnd_eq, mapEnd_mul_eq_mapEnd2]
    exact dimOf_eq_mapEnd_le (by rw [← mapEnd_mul_eq_mapEnd2, h6.mul_one_sub_self, mapEnd_eq_bot_iff]) _

theorem sub_add2 (f g h : LabelledNetwork M) : FinSystem.fn262 (f - h) ≤ FinSystem.fn262 (f - g) + FinSystem.fn262 (g - h) := by
  simpa only [sub_add_sub_cancel] using FinSystem.add_le_add14 (f - g) (g - h)

theorem sub_eq_sub10 (f g : LabelledNetwork M) : FinSystem.fn262 (f - g) = FinSystem.fn262 (g - f) := by rw [← neg_sub, FinSystem.sub_eq6]

theorem smul_le2 (c : K) (f : LabelledNetwork M) : FinSystem.fn262 (c • f) ≤ FinSystem.fn262 f :=
  FinSystem.dimOf_le_dimOf2 (LatticeSystem.Sub.mapEnd_smul_le_mapEnd c f ⊤)
end Sec49

variable (G : ImpIdemMulEqNe M) {φ ψ : LabelledNetwork M} {S T : M.Sub Unit}

def eqGtMul2 (φ : LabelledNetwork M) : LabelledNetwork M := (G.eq_eq_eq fun i => G.π i * φ).choose

theorem eqGt_mul_eq_mul (φ : LabelledNetwork M) (i : ℤ) : eqGtMul2 G φ * G.π i = G.π i * φ * G.π i :=
  (G.eq_eq_eq fun i => G.π i * φ).choose_spec i

theorem eqGt_one_eq_one : eqGtMul2 G 1 = 1 := G.eq309 fun i => by rw [eqGt_mul_eq_mul, mul_one, G.idem, one_mul]

theorem eqGt_zero_eq_zero3 : eqGtMul2 G 0 = 0 := G.eq309 fun i => by simp [eqGt_mul_eq_mul]

theorem eqGt_add_eq_eqGt5 (φ ψ : LabelledNetwork M) : eqGtMul2 G (φ + ψ) = eqGtMul2 G φ + eqGtMul2 G ψ := G.eq309 fun i => by
  simp only [eqGt_mul_eq_mul, add_mul, mul_add]

theorem eqGt_sub_eq_eqGt_sub_eqGt (φ ψ : LabelledNetwork M) : eqGtMul2 G (φ - ψ) = eqGtMul2 G φ - eqGtMul2 G ψ := G.eq309 fun i => by
  simp only [eqGt_mul_eq_mul, sub_mul, mul_sub]

theorem eqGt_smul_eq_smul (c : K) (φ : LabelledNetwork M) : eqGtMul2 G (c • φ) = c • eqGtMul2 G φ := G.eq309 fun i => by
  simp only [eqGt_mul_eq_mul, smul_mul_assoc, mul_smul_comm]

theorem mul_prOf_ici_add (i : ℤ) : G.π i * G.prOf (Set.Ici (i + 1)) = 0 := G.eq309 fun j => by
  rw [mul_assoc, G.prOf_mul_eq_mem_zero, zero_mul]
  split_ifs with h
  exacts [G.neImpImp i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem prOf_ici_mul_prOf {i : ℤ} (h : Stab φ (G.iSupGeDef i)) :
    G.prOf (Set.Ici i) * (φ * G.prOf (Set.Ici i)) = φ * G.prOf (Set.Ici i) := by
  rw [← mapEnd_le_mapEnd_iff (G.prOf_mul_prOf_eq_prOf _), mapEnd_mul_eq_mapEnd2, ← G.iSup_eq_mapEnd_prOf]
  exact h

variable {G} in
theorem mul_prOf_ici_eq (h : ∀ i, Stab φ (G.iSupGeDef i)) (i : ℤ) : G.π i * φ * G.prOf (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.prOf (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← prOf_ici_mul_prOf (h (i + 1)), ← mul_assoc, mul_prOf_ici_add, zero_mul]
  rw [← sub_zero (G.π i * φ * G.prOf (Set.Ici i)), ← zero, ← mul_sub, G.prOf_ici_sub_prOf]

variable {G} in
theorem eqGt_mul_eq_eqGt_mul_eqGt (h : ∀ i, Stab φ (G.iSupGeDef i)) (h' : ∀ i, Stab ψ (G.iSupGeDef i)) :
    eqGtMul2 G (φ * ψ) = eqGtMul2 G φ * eqGtMul2 G ψ := G.eq309 fun i => by
  have up : G.prOf (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← mapEnd_le_mapEnd_iff (G.prOf_mul_prOf_eq_prOf _), mapEnd_mul_eq_mapEnd2, ← G.iSup_eq_mapEnd_prOf]
    exact (LatticeSystem.Sub.mapEnd_le_mapEnd ψ (G.mapEnd_le_iSup2 le_rfl)).trans (h' i)
  calc eqGtMul2 G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [eqGt_mul_eq_mul, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← mul_prOf_ici_eq       h, mul_assoc _ (G.prOf _), up]
    _ = eqGtMul2 G φ * eqGtMul2 G ψ * G.π i := by rw [mul_assoc (eqGtMul2 G φ), eqGt_mul_eq_mul, ← eqGt_mul_eq_mul]; simp only [mul_assoc]

def fn256 (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.iSupGeDef i).mapEnd (G.π i)
def iSup2 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, fn256 G S i

theorem iSup_le_iSup2 (h : S ≤ T) : iSup2 G S ≤ iSup2 G T :=
  iSup_mono fun _ => LatticeSystem.Sub.mapEnd_le_mapEnd _ (inf_le_inf_right _ h)

theorem le_mapEnd (S : M.Sub Unit) (i : ℤ) : fn256 G S i ≤ mapEndTopDef (G.π i) := mapEnd_le_mapEnd2 _ _

theorem iSup_oneComap_bot_eq (i : ℤ) : G.iSupGeDef i ⊓ LatticeSystem.Sub.oneComapCompLeft (G.π i) ⊥ = G.iSupGeDef (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.antitone_iSup (by omega)) (le_oneComap_bot_iff.2 ?_))
  · set A := G.iSupGeDef i ⊓ LatticeSystem.Sub.oneComapCompLeft (G.π i) ⊥
    have fix : A.mapEnd (G.prOf (Set.Ici i)) = A := mapEnd_eq (G.prOf_mul_prOf_eq_prOf _) (inf_le_left.trans (G.iSup_eq_mapEnd_prOf i).le)
    rw [← fix, eq_add_of_sub_eq (G.prOf_ici_sub_prOf i), G.iSup_eq_mapEnd_prOf (i + 1)]
    refine (LatticeSystem.Sub.mapEnd_add_le_mapEnd _ _ A).trans (sup_le ?_ (mapEnd_le_mapEnd2 _ _))
    exact (le_oneComap_bot_iff.1 inf_le_right).trans_le bot_le
  · rw [G.iSup_eq_mapEnd_prOf, ← mapEnd_mul_eq_mapEnd2, mul_prOf_ici_add, mapEnd_eq_bot_iff]

theorem dimOf_eq_dimOf_dimOf (S : M.Sub Unit) (i : ℤ) :
    FinSystem.dimOf (fn256 G S i) = FinSystem.dimOf (S ⊓ G.iSupGeDef i) - FinSystem.dimOf (S ⊓ G.iSupGeDef (i + 1)) := by
  rw [FinSystem.dimOf_eq_dimOf_mapEnd_sub_add_dimOf (G.π i) (S ⊓ G.iSupGeDef i), inf_assoc, iSup_oneComap_bot_eq, add_sub_cancel_right, fn256]

theorem dimOf_iSup_mem_ico (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    FinSystem.dimOf (⨆ i ∈ Set.Ico a b, fn256 G S i) = FinSystem.dimOf (S ⊓ G.iSupGeDef a) - FinSystem.dimOf (S ⊓ G.iSupGeDef b) := by
  induction b, h using Int.leInduction with
  | base => simp [FinSystem.dimOf_bot_sub_eq]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have field101 : fn256 G S b ⊓ ⨆ i ∈ Set.Ico a b, fn256 G S i = ⊥ :=
      ((G.isCompl5 b).disjoint.mono ((le_mapEnd G S b).trans (G.mapEnd_le_iSup2 le_rfl))
        (iSup₂_le fun i hi => (le_mapEnd G S i).trans (G.mapEnd_le_ltLt2 hi.2))).eq_bot
    have add := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf (fn256 G S b) (⨆ i ∈ Set.Ico a b, fn256 G S i)
    rw [field101, FinSystem.dimOf_bot_sub_eq, add_zero, ih, dimOf_eq_dimOf_dimOf] at add
    rw [ins, iSup_insert, add]
    ring

theorem dimOf_iSup_eq_dimOf (S : M.Sub Unit) : FinSystem.dimOf (iSup2 G S) = FinSystem.dimOf S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, fn256 G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, fn256 G S i = iSup2 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := ValLattice.tendsto_eq_gt_atTop_iSup mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.iSupGeDef i := fun _ _ h => inf_le_inf_left S (G.antitone_iSup h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.iSupGeDef (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.iSupGeDef (-n) := fun _ _ h => G.antitone_iSup (by omega)
    have top : ⨆ n : ℕ, G.iSupGeDef (-n) = ⊤ := top_le_iff.1 (G.iSup_eq_top2.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.antitone_iSup (by omega))))
    have := ValLattice.tendsto_eq_gt_atTop_iSup (a := fun n : ℕ => S ⊓ G.iSupGeDef (-n)) fun _ _ h => anti (by omega)
    rwa [← ValLattice.iSup_eq_iSup3 mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.iSupGeDef n)) atTop (𝓝 0) := by
    have := ValLattice.tendsto_eq_gt_atTop_iInf anti
    rw [← inf_iInf, G.iInf_iSup_eq_bot, inf_bot_eq, ValLattice.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, FinSystem.eq_dimOf, ← dimOf_iSup_mem_ico G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem iSup_eq (h : ∀ i, Stab (G.π i) S) : iSup2 G S = S :=
  FinSystem.eq282 (iSup_le fun i => (LatticeSystem.Sub.mapEnd_le_mapEnd _ inf_le_left).trans (h i)) (dimOf_iSup_eq_dimOf G S).ge

theorem iSup_top_eq_top : iSup2 G ⊤ = ⊤ := iSup_eq fun _ => le_top

variable {G} in
theorem iSup_mapEnd_eqGt_le_iSup_mapEnd (h : ∀ i, Stab φ (G.iSupGeDef i)) (S : M.Sub Unit) :
    (iSup2 G S).mapEnd (eqGtMul2 G φ) ≤ iSup2 G (S.mapEnd φ) := by
  rw [iSup2, FinSystem.iSup_sub_mapEnd_eq]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.iSupGeDef i).mapEnd (G.prOf (Set.Ici i)) = S ⊓ G.iSupGeDef i :=
    mapEnd_eq (G.prOf_mul_prOf_eq_prOf _) (inf_le_right.trans (G.iSup_eq_mapEnd_prOf i).le)
  rw [fn256, ← LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, eqGt_mul_eq_mul, ← mul_prOf_ici_eq h, LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, fix, LatticeSystem.Sub.mapEnd_mul_eq_mapEnd]
  exact LatticeSystem.Sub.mapEnd_le_mapEnd _ (le_inf (LatticeSystem.Sub.mapEnd_le_mapEnd φ inf_le_left)
    ((LatticeSystem.Sub.mapEnd_le_mapEnd φ inf_le_right).trans (h i)))

variable {G} in
theorem mapEnd_eqGt_le_iSup (h : ∀ i, Stab φ (G.iSupGeDef i)) : mapEndTopDef (eqGtMul2 G φ) ≤ iSup2 G (mapEndTopDef φ) := by
  simpa only [iSup_top_eq_top, mapEndTopDef] using iSup_mapEnd_eqGt_le_iSup_mapEnd h ⊤

variable {G} in
theorem eqGt_le5 (h : ∀ i, Stab φ (G.iSupGeDef i)) : FinSystem.fn262 (eqGtMul2 G φ) ≤ FinSystem.fn262 φ :=
  (FinSystem.dimOf_le_dimOf2 (mapEnd_eqGt_le_iSup h)).trans_eq (dimOf_iSup_eq_dimOf G _)

variable {G} in
theorem iSup_mapEnd_eqGt_one {u : (LabelledNetwork M)ˣ} (h : ∀ i, Stab u.1 (G.iSupGeDef i)) (h' : ∀ i, Stab u⁻¹.1 (G.iSupGeDef i))
    (S : M.Sub Unit) : (iSup2 G S).mapEnd (eqGtMul2 G u.1) = iSup2 G (S.mapEnd u.1) := by
  let v : (LabelledNetwork M)ˣ := ⟨eqGtMul2 G u.1, eqGtMul2 G u⁻¹.1, by rw [← eqGt_mul_eq_eqGt_mul_eqGt h h', Units.mul_inv, eqGt_one_eq_one],
    by rw [← eqGt_mul_eq_eqGt_mul_eqGt h' h, Units.inv_mul, eqGt_one_eq_one]⟩
  refine FinSystem.eq282 (iSup_mapEnd_eqGt_le_iSup_mapEnd h S) ?_
  rw [dimOf_iSup_eq_dimOf, dimOf_eq_mapEnd_one u, ← dimOf_iSup_eq_dimOf G S]
  exact (dimOf_eq_mapEnd_one v _).ge

end CoreLib.JetTheory.NSClosed
