module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf
public import Arithmetic.CoreLib.ModularVal.SpreadLeSpread

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib.NSExistsIntermediateField
open ModularVal LatticeSystem FinSystem
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [ModularVal L] [Lattice L'] [ModularVal L'] {P : L → L' → Prop}

theorem spread_le_spread_of_exists (iso : ∀ {a a' b b'}, P a a' → P b b' → spread a' b' = spread a b)
    (dense : ∀ a, a ∈ absExistsZero {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → spread c x' ≤ spread a x := by
  choose b hb imp2 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux363 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [le_add18 (b m) a (b n), spread_eq_spread2 (b m) a, imp2 m, imp2 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (spread a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, le_add18 c (b' n) x', spread_eq_spread2 c (b' n), le_add18 (b n) a x, spread_eq_spread2 (b n) a, imp2 n]

theorem imp_eq_and_eq2 (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ absExistsZero {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → spread a' b' = spread a b := fun {a a' b b'} ha hb => by
    simp only [spread]
    linarith [modular a b, modular a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using spread_le_spread_of_exists iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq345 (le_antisymm ((hf a a a' h).trans_eq (spread_eq_zero a)) (zero_le_spread2 _ _))
  have subLe : ∀ a b, spread (f a) (f b) ≤ spread a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, imp2⟩ := dense b (ε / 2) (half_pos hε)
    linarith [le_add18 (f a) x' (f b), spread_eq_spread2 x' (f b), hf a x x' hx, hf b x x' hx, le_add18 a b x]
  have h6 : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, imp2⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_sub_abs_le3 (f a) x')
    have h₂ := abs_le.1 (abs_sub_abs_le3 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine eq194 dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (subLe _ _).trans (spread_le_spread7 ..)) (fun _ _ => (spread_le_spread7 ..).trans (subLe _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine eq194 dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (subLe _ _).trans (spread_le_spread7 ..)) (fun _ _ => (spread_le_spread7 ..).trans (subLe _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => eq179 (mono.map_inf_le a b) ?_⟩, ext, h6⟩
  have h := modular (f a) (f b)
  rw [← hsup, h6, h6, h6] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [h6 (a ⊓ b), modular a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : FinSystem.{u} R}

theorem dimOf_eq_dimOf2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    dimOf (B.pullback t : N.Sub ι) = dimOf (⊤ : N.Sub ι) + dimOf B - dimOf ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [rel_toReal_eq_dimOf le_sup_right, rel_toReal_eq_dimOf le_top] at e
  linarith

theorem app_eq_of_exists_hom {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (dimOf_eq_dimOf3 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → dimOf A' = dimOf A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ absExistsZero {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toLatticeSystem.Hom N'.toLatticeSystem, FintypeSubDimOf χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    imp_eq_and_eq2 (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) dimOf_eq_dimOf3 sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), dimOf (f ι A) = dimOf A := hlg
  have subLe : ∀ ι [Fintype ι] (A B : N.Sub ι), spread (f ι A) (f ι B) ≤ spread A B := fun ι _ =>
    spread_le_spread5 (OrderHomClass.mono (f ι)) (hlg ι)
  have h6 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine eq194 (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (subLe κ (A.map t) (B.map t)).trans (spread_map_sub_map t A B)
    · exact (spread_map_sub_map t (f ι A) (f ι B)).trans (subLe ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => ValLattice.eq_bot6 ((hlg ι ⊥).trans dimOf_bot_sub_eq).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.pullback t) = (f κ B).pullback t := fun {ι κ} _ _ t B => by
    refine eq282 (Sub.map_le_iff_le_pullback.1 ?_) (le_of_eq ?_)
    · rw [← h6]
      exact OrderHomClass.mono (f κ) (Sub.pullback_map_le t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← h6]
        exact SupHomClass.map_sup (f κ) _ B
      rw [dimOf_eq_dimOf2, ← e, ← htop, hlg, hlg, hlg, hlg, dimOf_eq_dimOf2]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, h6, hcomap⟩, hlg, ext⟩

end CoreLib.NSExistsIntermediateField
