module

public import Arithmetic.CoreLib.ModularVal.ZeroLeRel
public import Arithmetic.CoreLib.TendstoAtTopAndFilter

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib.NSEq25
open ModularVal
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, ValLattice (L i)]

def Eq7 (a b : ∀ i, L i) : Prop := Tendsto (fun i => spread (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem Eq7.aux217 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, spread (a i) (b i) ≤ f i) :
    Eq7 𝒰 L a b := squeeze_zero (fun _ => zero_le_spread2 ..) h hf

theorem Eq7.aux343 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : Eq7 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, spread_eq_zero])

theorem Eq7.symm {a b : ∀ i, L i} (h : Eq7 𝒰 L a b) : Eq7 𝒰 L b a := .aux217 h fun _ => (spread_eq_spread2 ..).le

theorem Eq7.trans {a b c : ∀ i, L i} (h : Eq7 𝒰 L a b) (h' : Eq7 𝒰 L b c) : Eq7 𝒰 L a c :=
  .aux217 (by simpa using Tendsto.add h h') fun i => le_add18 _ (b i) _

theorem Eq7.aux20 {a a' b b' : ∀ i, L i} (h : Eq7 𝒰 L a a') (h' : Eq7 𝒰 L b b') : Eq7 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : Eq7 𝒰 L (a ⊔ b) (a' ⊔ b) := .aux217 h fun _ => spread_le_spread7 ..
  have h₂ : Eq7 𝒰 L (b ⊔ a') (b' ⊔ a') := .aux217 h' fun _ => spread_le_spread7 ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem Eq7.aux41 {a a' b b' : ∀ i, L i} (h : Eq7 𝒰 L a a') (h' : Eq7 𝒰 L b b') : Eq7 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : Eq7 𝒰 L (a ⊓ b) (a' ⊓ b) := .aux217 h fun _ => spread_le_spread4 ..
  have h₂ : Eq7 𝒰 L (b ⊓ a') (b' ⊓ a') := .aux217 h' fun _ => spread_le_spread4 ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def eqGtOf_forall : Setoid (∀ i, L i) := ⟨Eq7 𝒰 L, fun _ => .aux343 (.of_forall fun _ => rfl), .symm, .trans⟩

def QuotientEqGtVariable : Type u := Quotient (eqGtOf_forall 𝒰 L)

variable {L}

def QuotientEqGtVariable.mk (a : ∀ i, L i) : QuotientEqGtVariable 𝒰 L := Quotient.mk (eqGtOf_forall 𝒰 L) a

variable {𝒰}

theorem QuotientEqGtVariable.surjective_eq : Function.Surjective (QuotientEqGtVariable.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem QuotientEqGtVariable.eq_iff2 {a b : ∀ i, L i} : QuotientEqGtVariable.mk 𝒰 a = QuotientEqGtVariable.mk 𝒰 b ↔ Eq7 𝒰 L a b := Quotient.eq

instance : Max (QuotientEqGtVariable 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => Eq7.aux20 h h'⟩
instance : Min (QuotientEqGtVariable 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => Eq7.aux41 h h'⟩

theorem QuotientEqGtVariable.eq489 (a b : ∀ i, L i) : QuotientEqGtVariable.mk 𝒰 (a ⊔ b) = QuotientEqGtVariable.mk 𝒰 a ⊔ QuotientEqGtVariable.mk 𝒰 b := rfl
theorem QuotientEqGtVariable.eq480 (a b : ∀ i, L i) : QuotientEqGtVariable.mk 𝒰 (a ⊓ b) = QuotientEqGtVariable.mk 𝒰 a ⊓ QuotientEqGtVariable.mk 𝒰 b := rfl

instance : Lattice (QuotientEqGtVariable 𝒰 L) :=
  Lattice.mk'
    (QuotientEqGtVariable.surjective_eq.forall₂.2 fun a b => congrArg (QuotientEqGtVariable.mk 𝒰) (sup_comm a b))
    (QuotientEqGtVariable.surjective_eq.forall₃.2 fun a b c => congrArg (QuotientEqGtVariable.mk 𝒰) (sup_assoc a b c))
    (QuotientEqGtVariable.surjective_eq.forall₂.2 fun a b => congrArg (QuotientEqGtVariable.mk 𝒰) (inf_comm a b))
    (QuotientEqGtVariable.surjective_eq.forall₃.2 fun a b c => congrArg (QuotientEqGtVariable.mk 𝒰) (inf_assoc a b c))
    (QuotientEqGtVariable.surjective_eq.forall₂.2 fun _ _ => congrArg (QuotientEqGtVariable.mk 𝒰) sup_inf_self)
    (QuotientEqGtVariable.surjective_eq.forall₂.2 fun _ _ => congrArg (QuotientEqGtVariable.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def QuotientEqGtVariable.eqEq6 : LatticeHom (∀ i, L i) (QuotientEqGtVariable 𝒰 L) := ⟨⟨QuotientEqGtVariable.mk 𝒰, QuotientEqGtVariable.eq489⟩, QuotientEqGtVariable.eq480⟩

theorem QuotientEqGtVariable.monotone_eq : Monotone (QuotientEqGtVariable.mk 𝒰 (L := L)) := OrderHomClass.mono (QuotientEqGtVariable.eqEq6 𝒰 L)

theorem QuotientEqGtVariable.le240 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    QuotientEqGtVariable.mk 𝒰 a ≤ QuotientEqGtVariable.mk 𝒰 b :=
  sup_eq_right.1 (QuotientEqGtVariable.eq_iff2.2 (.aux343 (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (QuotientEqGtVariable 𝒰 L) where
  top := QuotientEqGtVariable.mk 𝒰 ⊤
  le_top := QuotientEqGtVariable.surjective_eq.forall.2 fun _ => QuotientEqGtVariable.monotone_eq le_top
  bot := QuotientEqGtVariable.mk 𝒰 ⊥
  bot_le := QuotientEqGtVariable.surjective_eq.forall.2 fun _ => QuotientEqGtVariable.monotone_eq bot_le

theorem filter_le_and_filter {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := of_exists2 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (ValLattice.isLUB_range_eq_gt_iSup mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (le79 (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem le_and_sub {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := of_exists2 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (ValLattice.isGLB_range_eq_gt anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (le79 (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem QuotientEqGtVariable.monotone_and_eq {A : ℕ → QuotientEqGtVariable 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, QuotientEqGtVariable.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientEqGtVariable.surjective_eq (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, QuotientEqGtVariable.eq489, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem QuotientEqGtVariable.antitone_and_eq {A : ℕ → QuotientEqGtVariable 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, QuotientEqGtVariable.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientEqGtVariable.surjective_eq (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [QuotientEqGtVariable.eq480, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), totalOf (L i) ≤ C)
include hC

theorem tendsto_eq_gt_eq_gt (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (fn139 𝒰 fun i => val (a i))) :=
  tendsto5 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (ValLattice.zero_le28 _)).trans_le ((ValLattice.le_totalOf2 _).trans hi))

theorem Eq7.eq_eq5 {a b : ∀ i, L i} (h : Eq7 𝒰 L a b) :
    (fn139 𝒰 fun i => val (a i)) = fn139 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_eq_gt_eq_gt hC a).sub (tendsto_eq_gt_eq_gt hC b)).abs h fun _ => abs_sub_abs_le3 ..

def QuotientEqGtVariable.val : QuotientEqGtVariable 𝒰 L → ℝ := Quotient.lift (fun a => fn139 𝒰 fun i => CoreLib.val (a i)) fun _ _ h => Eq7.eq_eq5 hC h

theorem QuotientEqGtVariable.tendsto_eq_gt4 (a : ∀ i, L i) : Tendsto (fun i => CoreLib.val (a i)) 𝒰 (𝓝 (QuotientEqGtVariable.val hC (QuotientEqGtVariable.mk 𝒰 a))) :=
  tendsto_eq_gt_eq_gt hC a

theorem QuotientEqGtVariable.modular (A B : QuotientEqGtVariable 𝒰 L) : QuotientEqGtVariable.val hC (A ⊔ B) + QuotientEqGtVariable.val hC (A ⊓ B) = QuotientEqGtVariable.val hC A + QuotientEqGtVariable.val hC B := by
  obtain ⟨a, rfl⟩ := QuotientEqGtVariable.surjective_eq A
  obtain ⟨b, rfl⟩ := QuotientEqGtVariable.surjective_eq B
  exact tendsto_nhds_unique ((QuotientEqGtVariable.tendsto_eq_gt4 hC (a ⊔ b)).add (QuotientEqGtVariable.tendsto_eq_gt4 hC (a ⊓ b)))
    (((QuotientEqGtVariable.tendsto_eq_gt4 hC a).add (QuotientEqGtVariable.tendsto_eq_gt4 hC b)).congr fun i => (ModularVal.modular (a i) (b i)).symm)

theorem QuotientEqGtVariable.strict : StrictMono (QuotientEqGtVariable.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := QuotientEqGtVariable.surjective_eq A
  obtain ⟨b, rfl⟩ := QuotientEqGtVariable.surjective_eq B
  have hb : QuotientEqGtVariable.mk 𝒰 (a ⊔ b) = QuotientEqGtVariable.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => spread (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (QuotientEqGtVariable.val hC (QuotientEqGtVariable.mk 𝒰 (a ⊔ b)) - QuotientEqGtVariable.val hC (QuotientEqGtVariable.mk 𝒰 a))) :=
    ((QuotientEqGtVariable.tendsto_eq_gt4 hC (a ⊔ b)).sub (QuotientEqGtVariable.tendsto_eq_gt4 hC a)).congr fun i => (spread_eq_sub le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => zero_le_spread2 ..).lt_of_ne fun h => hAB.ne (QuotientEqGtVariable.eq_iff2.2 ?_))
  rwa [← h] at hd

theorem QuotientEqGtVariable.up (A : ℕ → QuotientEqGtVariable 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => QuotientEqGtVariable.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => QuotientEqGtVariable.val hC (A n)) atTop (𝓝 (QuotientEqGtVariable.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientEqGtVariable.monotone_and_eq hA
  obtain rfl : A = fun n => QuotientEqGtVariable.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, fn94⟩ := filter_le_and_filter ha (fun n => QuotientEqGtVariable.tendsto_eq_gt4 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, QuotientEqGtVariable.mk 𝒰 (a n) ≤ QuotientEqGtVariable.mk 𝒰 b := fun n => QuotientEqGtVariable.le240 (hab n)
  refine ⟨QuotientEqGtVariable.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientEqGtVariable.val hC (QuotientEqGtVariable.mk 𝒰 b) = ⨆ n, QuotientEqGtVariable.val hC (QuotientEqGtVariable.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((QuotientEqGtVariable.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (QuotientEqGtVariable.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (QuotientEqGtVariable.tendsto_eq_gt4 hC b) (fn94 k)).trans (add_le_add_right hk.le _)

theorem QuotientEqGtVariable.fn19 (A : ℕ → QuotientEqGtVariable 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => QuotientEqGtVariable.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => QuotientEqGtVariable.val hC (A n)) atTop (𝓝 (QuotientEqGtVariable.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientEqGtVariable.antitone_and_eq hA
  obtain rfl : A = fun n => QuotientEqGtVariable.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, fn94⟩ := le_and_sub ha (fun n => QuotientEqGtVariable.tendsto_eq_gt4 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, QuotientEqGtVariable.mk 𝒰 b ≤ QuotientEqGtVariable.mk 𝒰 (a n) := fun n => QuotientEqGtVariable.le240 (hab n)
  refine ⟨QuotientEqGtVariable.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientEqGtVariable.val hC (QuotientEqGtVariable.mk 𝒰 b) = ⨅ n, QuotientEqGtVariable.val hC (QuotientEqGtVariable.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((QuotientEqGtVariable.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (QuotientEqGtVariable.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (QuotientEqGtVariable.tendsto_eq_gt4 hC b) (fn94 k))

@[reducible] def QuotientEqGtVariable.eqModularEqModularStrict : ModularVal (QuotientEqGtVariable 𝒰 L) where
  val := QuotientEqGtVariable.val hC
  modular := QuotientEqGtVariable.modular hC
  strict := QuotientEqGtVariable.strict hC
  up := QuotientEqGtVariable.up hC
  down := QuotientEqGtVariable.fn19 hC

theorem QuotientEqGtVariable.bot_eq_zero3 : QuotientEqGtVariable.val hC ⊥ = 0 :=
  eq_eq5 (tendsto_const_nhds.congr fun _ => ValLattice.val_bot.symm)

@[reducible] def QuotientEqGtVariable.eqS : ValLattice (QuotientEqGtVariable 𝒰 L) := @ValLattice.eqSSupEq _ _ _ (QuotientEqGtVariable.eqModularEqModularStrict hC) (QuotientEqGtVariable.bot_eq_zero3 hC)

end CoreLib.NSEq25
