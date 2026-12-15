module

public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2
import Arithmetic.CoreLib.ModP.RenamingImageEqGt
import Arithmetic.CoreLib.ModP.OfLinearMapToLinearMapCompSymm
import Arithmetic.CoreLib.ModP.NotIsUnitAddMul

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.ModP

section Digits
variable (p : ℕ)
def truncMod (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def pDigit (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def divZModPow (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem truncMod_eq_castHom_pow_dvd_pow {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    truncMod p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [truncMod, ZMod.natCast_val, ZMod.castHom_apply]
private theorem aux9 : 0 < p := (Fact.out : p.Prime).pos
private theorem truncMod_zMod_pow_eq {j n : ℕ} (h : j ≤ n) (v : ℕ) : truncMod p j (v : ZMod (p ^ n)) = v := by
  rw [truncMod_eq_castHom_pow_dvd_pow h, map_natCast]
private theorem eq229 (j : ℕ) {q : ℕ} (x : ZMod q) : (truncMod p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem pDigit_eq_div_pow (i : ℕ) {q : ℕ} (x : ZMod q) : (pDigit p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem divZ_eq_div (j : ℕ) (x : ZMod (p ^ (j + 1))) : (divZModPow p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem pDigit_zMod_pow_eq_pow {i n : ℕ} (h : i < n) (v : ℕ) : pDigit p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [pDigit, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem divZ_zMod_pow_add (j v : ℕ) : divZModPow p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [divZModPow, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def castHomDvd_pow_selfSucc_ne_zero (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem pDigit_zero_eq_castHom {n : ℕ} (x : ZMod (p ^ (n + 1))) : pDigit p 0 x = castHomDvd_pow_selfSucc_ne_zero p n x := by
  rw [pDigit, pow_zero, Nat.div_one, ZMod.natCast_val, castHomDvd_pow_selfSucc_ne_zero, ZMod.castHom_apply]
private theorem cardDiv_eq_gt {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : CardDivEq f) : CardDivEq fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem injective_zMod_pow_add (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (pDigit p 0 x, divZModPow p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [pDigit_eq_div_pow, divZ_eq_div, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem truncMod_add_eq_truncMod {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : truncMod p j (x + y) = truncMod p j x + truncMod p j y := by
  rw [truncMod_eq_castHom_pow_dvd_pow h, truncMod_eq_castHom_pow_dvd_pow h, truncMod_eq_castHom_pow_dvd_pow h, map_add]
theorem truncMod_mul_eq_truncMod {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : truncMod p j (x * y) = truncMod p j x * truncMod p j y := by
  rw [truncMod_eq_castHom_pow_dvd_pow h, truncMod_eq_castHom_pow_dvd_pow h, truncMod_eq_castHom_pow_dvd_pow h, map_mul]
theorem truncMod_eq_castHom_pow_dvd_pow_zMod_pow {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    truncMod p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := truncMod_eq_castHom_pow_dvd_pow h x
theorem truncMod_eq2 {n : ℕ} (x : ZMod (p ^ n)) : truncMod p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem truncMod_eq_truncMod {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : truncMod p i (truncMod p j x) = truncMod p i x :=
  truncMod_zMod_pow_eq h _
theorem truncMod_eq_truncMod_iff {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    truncMod p j x = truncMod p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [truncMod_eq_castHom_pow_dvd_pow h, truncMod_eq_castHom_pow_dvd_pow h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← truncMod_eq_castHom_pow_dvd_pow h, truncMod, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem isUnit_truncMod {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (truncMod p j x) := by
  rw [truncMod_eq_castHom_pow_dvd_pow h]
  exact hx.map _
theorem isUnit_iff_pDigit_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ pDigit p 0 x ≠ 0 := by
  rw [pDigit, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem pDigit_truncMod_eq_pDigit {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : pDigit p i (truncMod p j x) = pDigit p i x :=
  pDigit_zMod_pow_eq_pow h _
theorem pDigit_divZ_eq_pDigit (i j : ℕ) (x : ZMod (p ^ (j + 1))) : pDigit p i (divZModPow p j x) = pDigit p (i + 1) x := by
  rw [pDigit, divZ_eq_div, Nat.div_div_eq_div_mul, ← pow_succ', pDigit]
theorem pDigit_zero_add_eq {n : ℕ} (x y : ZMod (p ^ (n + 1))) : pDigit p 0 (x + y) = pDigit p 0 x + pDigit p 0 y := by
  simp only [pDigit_zero_eq_castHom, map_add]
theorem pDigit_zero_mul_eq {n : ℕ} (x y : ZMod (p ^ (n + 1))) : pDigit p 0 (x * y) = pDigit p 0 x * pDigit p 0 y := by
  simp only [pDigit_zero_eq_castHom, map_mul]
theorem cardDiv_truncMod_zMod_pow {j n : ℕ} (h : j ≤ n) : CardDivEq (truncMod p j : ZMod (p ^ n) → _) := by
  rw [funext (truncMod_eq_castHom_pow_dvd_pow h)]
  exact cardDiv2 (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem injective_zMod_pow_fin (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => pDigit p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => injective_zMod_pow_add n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [pDigit_divZ_eq_pDigit, Fin.val_succ] using congrFun h i.succ
private theorem bijective_zMod_pow_fin (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => pDigit p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injective_zMod_pow_fin n, by simp⟩
private theorem bijective_zMod_pow_add (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (pDigit p 0 x, divZModPow p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injective_zMod_pow_add j, by simp [pow_succ']⟩
theorem cardDiv_pDigit_zMod_pow {i n : ℕ} (h : i < n) : CardDivEq (pDigit p i : ZMod (p ^ n) → _) :=
  (cardDiv_eq_gt (bijective_zMod_pow_fin n)
    (cardDiv2 (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem cardDiv_divZ (j : ℕ) : CardDivEq (divZModPow p j) :=
  (cardDiv_eq_gt (bijective_zMod_pow_add j)
    (cardDiv2 (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem bijective_zMod_pow_fin_eq_gt_pDigit (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => pDigit p i x :=
  bijective_zMod_pow_fin n
theorem bijective_zMod_pow_add_one_eq_gt (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (pDigit p 0 x, divZModPow p j x) :=
  bijective_zMod_pow_add j
theorem zMod_pow_zMod_pow (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    divZModPow p j (x + y) = divZModPow p j x + divZModPow p j y + κ (pDigit p 0 x) (pDigit p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, divZ_zMod_pow_add, split, Nat.mul_add_div aux9]
  simp [divZModPow, pDigit_eq_div_pow]
theorem zMod_pow_divZ_mul (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    divZModPow p j (β * x) = truncMod p j β * divZModPow p j x + κ (pDigit p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, divZ_zMod_pow_add, split, Nat.mul_add_div aux9, Nat.cast_add, Nat.cast_mul]
  simp only [truncMod, divZModPow, pDigit_eq_div_pow, pow_zero, Nat.div_one]
theorem divZ_add_eq_divZ (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    divZModPow p j (x + up p j y) = divZModPow p j x + y ∧ pDigit p 0 (x + up p j y) = pDigit p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, divZ_zMod_pow_add, Nat.add_mul_div_left _ _ aux9, Nat.cast_add, ZMod.natCast_zmod_val, divZModPow]
  · rw [cast, pDigit_zMod_pow_eq_pow j.succ_pos]
    simp [pDigit]
theorem truncMod_eq_mul (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (truncMod p j x) = p * x := by
  rw [up, eq229, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem zMod_pow_add_one_of_exists_imp {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      pDigit p i (∑ α, a α * x α) = ∑ α, pDigit p 0 (a α) * pDigit p i (x α) + κ fun α => truncMod p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, pDigit_zMod_pow_eq_pow hi, split, Nat.mul_add_div (pow_pos aux9 i), Nat.cast_add, Nat.cast_sum]
  simp only [eq229, pDigit, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section Sec128
def carrierEqAbsAtTopSingle (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def carrierEqAbsAtTopSingle.Within {R : Type} [CommRing R] (g : carrierEqAbsAtTopSingle R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem carrierEqAbsAtTopSingle.within {R : Type} [CommRing R] (g : carrierEqAbsAtTopSingle R) : ∀ᶠ n in atTop, carrierEqAbsAtTopSingle.Within g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n field35 le24
  refine ⟨fun l hl => hN l (field35.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with imp2 | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 imp2, hk⟩)).trans_lt le24
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def linForm (a : ℕ →₀ ZMod q) : Omega → ZMod q := fun ω => a.sum fun l c => c * coordOf q (ι l) ω
def rangeImageEq (n : ℕ) : Finset CoordIdx := (Finset.range n).image fun l => coordIdx q (ι l)
private theorem renaming_actOn_one_rangeImage (hq : 2 ≤ q) {g : carrierEqAbsAtTopSingle (ZMod q)} {n : ℕ} (h : carrierEqAbsAtTopSingle.Within g n) :
    Renaming (NSEq15.actOn ι hq g.1) (rangeImageEq q ι n) :=
  NSEq15.renaming_image_eq_gt ι hq (NSEq15.actOn_symm_eq2 ι hq g.1) (fun ω _ => NSEq15.actOn_symm_eq ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem renaming_one_rangeImage_of_exists_carrierEq : ∃ ρ : carrierEqAbsAtTopSingle (ZMod q) →* Ren, 2 ≤ q → ∀ g, (∀ a, permute (ρ g) (linForm q ι a) = linForm q ι (g.1 a)) ∧
    ∀ n, carrierEqAbsAtTopSingle.Within g n → Renaming (ρ g).1 (rangeImageEq q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((NSEq15.actOn ι hq).comp (carrierEqAbsAtTopSingle (ZMod q)).subtype).codRestrict (RenamingGroup CoordIdx) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => NSEq15.actOn_symm_eq2 ι hq g.1 ω a, fun n => renaming_actOn_one_rangeImage q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (carrierEqAbsAtTopSingle.within g).exists
    exact ⟨_, renaming_actOn_one_rangeImage q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def fn258 : carrierEqAbsAtTopSingle (ZMod q) →* Ren := (renaming_one_rangeImage_of_exists_carrierEq q ι).choose
variable {q}
theorem permute_linForm_eq_linForm_one (hq : 2 ≤ q) (g : carrierEqAbsAtTopSingle (ZMod q)) (a) : permute (fn258 q ι g) (linForm q ι a) = linForm q ι (g.1 a) :=
  ((renaming_one_rangeImage_of_exists_carrierEq q ι).choose_spec hq g).1 a
theorem renaming_one_rangeImage (hq : 2 ≤ q) {g : carrierEqAbsAtTopSingle (ZMod q)} {n} (h : carrierEqAbsAtTopSingle.Within g n) : Renaming (fn258 q ι g).1 (rangeImageEq q ι n) :=
  ((renaming_one_rangeImage_of_exists_carrierEq q ι).choose_spec hq g).2 n h
theorem linForm_single_one_eq (l : ℕ) : linForm q ι (Finsupp.single l 1) = coordOf q (ι l) :=
  funext fun ω => NSEq15.one_single_eq ι ω l
theorem linForm_add_eq_linForm_add_linForm (a b) : linForm q ι (a + b) = fun ω => linForm q ι a ω + linForm q ι b ω :=
  funext fun ω => (NSEq15.ev q ι ω).map_add a b
theorem linForm_smul_eq_gt (c : ZMod q) (a) : linForm q ι (c • a) = fun ω => c * linForm q ι a ω :=
  funext fun ω => (NSEq15.ev q ι ω).map_smul c a
theorem dependsOn_linForm_rangeImage_set {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (linForm q ι a) (rangeImageEq q ι n : Set CoordIdx) :=
  fun _ _ agree => NSEq15.eq152 ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem oneEq_rangeImage_fin_eq (hq : 2 ≤ q) (n : ℕ) : (Struct4.oneEq (rangeImageEq q ι n)).Is fun ω (l : Fin n) => coordOf q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (NSEq15.coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (NSEq15.coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem renaming_one_image_eq (hq : 2 ≤ q) {g : carrierEqAbsAtTopSingle (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (fn258 q ι g).1 (s.image (fun l => coordIdx q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => coordIdx q (ι l)) := by
  obtain ⟨n, hn⟩ := (carrierEqAbsAtTopSingle.within g).exists
  rw [← Finset.image_union]
  refine NSEq15.renaming_image_eq_gt ι hq (fun ω a => congrFun (permute_linForm_eq_linForm_one ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((renaming_one_rangeImage ι hq hn).inv2.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def mapRangePDigitZero (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (pDigit p 0) (by simp [pDigit])
private theorem mapRange_eq_inclOf_castHom (a : ℕ →₀ ZMod (p ^ (n + 1))) : mapRangePDigitZero a = NSEq15.inclOf (castHomDvd_pow_selfSucc_ne_zero p n) a :=
  Finsupp.ext fun l => pDigit_zero_eq_castHom (a l)
private theorem zMod_pow_add_one_dvd {x : ZMod (p ^ (n + 1))} (h : pDigit p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [pDigit, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def fn134 (p n : ℕ) [Fact p.Prime] : NSEq15.Imp (castHomDvd_pow_selfSucc_ne_zero p n) where
  sec c := c.val
  secZeroEq := by simp
  secOneEq := by rw [ZMod.val_one, Nat.cast_one]
  secEq c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zMod_pow_add_one_dvd ((pDigit_zero_eq_castHom x).trans h)
theorem eq_and_within : ∃ b : carrierEqAbsAtTopSingle (ZMod (p ^ (n + 1))) →* carrierEqAbsAtTopSingle (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (mapRangePDigitZero a) = mapRangePDigitZero (g.1 a)) ∧ ∀ h m, carrierEqAbsAtTopSingle.Within h m → ∃ g, b g = h ∧ carrierEqAbsAtTopSingle.Within g m := by
  let b : carrierEqAbsAtTopSingle (ZMod (p ^ (n + 1))) →* carrierEqAbsAtTopSingle (ZMod p) :=
    { toFun g := ⟨NSEq15.ofLinearMapToLinearMapComp_symm (castHomDvd_pow_selfSucc_ne_zero p n) g.1, g.2.mono fun l hl => by
        rw [NSEq15.ofLinear_eq_linearCombination_toLinearMap, NSEq15.linearCombination_single_one_eq, LinearEquiv.coe_coe, hl, NSEq15.inclOf_single_eq_single, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (NSEq15.linearCombination_one_eq_one _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (NSEq15.linearCombination_mul_eq_linearCombination _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, carrierEqAbsAtTopSingle.Within h m → carrierEqAbsAtTopSingle.Within g m := fun h => by
    obtain ⟨g, hg, col⟩ := (fn134 p n).ofLinear_eq_and_single h.1 _ fun l => (fn134 p n).inclOf_lift_eq (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, NSEq15.Imp.lift_single_one_eq]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((fn134 p n).lift_support_subset_support _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [mapRange_eq_inclOf_castHom, mapRange_eq_inclOf_castHom]
  exact NSEq15.linearCombination_inclOf_eq_inclOf _ g.1.toLinearMap a
private theorem one_single_one_eq {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => mapRangePDigitZero (a i)) (i : σ ↪ ℕ) :
    ∃ g : carrierEqAbsAtTopSingle (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, field35, imp2⟩ := NSEq15.atTop_single_one_eq _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (fn134 p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (fn134 p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have fn94 : ∀ l, NSEq15.inclOf (castHomDvd_pow_selfSucc_ne_zero p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [imp2, mapRange_eq_inclOf_castHom, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, NSEq15.Imp.inclOf_lift_eq]
  obtain ⟨g, -, col⟩ := (fn134 p n).ofLinear_eq_and_single g₀ v fn94
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [field35, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, NSEq15.Imp.lift_single_one_eq]
private theorem isUniform_eq_gt_linForm3 [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : carrierEqAbsAtTopSingle (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    IsUniform fun ω α => linForm q ι (a α) ω := by
  convert (isUniform_eq_gt_coordOf2 hq (i.trans ι)).permute (fn258 q ι g) using 1
  funext ω α
  rw [← h, ← permute_linForm_eq_linForm_one ι hq, linForm_single_one_eq]
  rfl
theorem eq339 {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => mapRangePDigitZero (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : carrierEqAbsAtTopSingle (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  one_single_one_eq a h i
theorem isUniform_eq_gt_linForm {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => mapRangePDigitZero (a i)) : IsUniform fun ω α => linForm _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := one_single_one_eq a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact isUniform_eq_gt_linForm3 ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem isUniform_eq_gt_linForm2 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : IsUniform fun ω α => linForm p ι (a α) ω := by
  obtain ⟨g, field35, hg⟩ := NSEq15.atTop_single_one_eq a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact isUniform_eq_gt_linForm3 ι (Fact.out : p.Prime).two_le (g := ⟨g, field35⟩) hg
private theorem updateRow_add_mul_smul {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem aux337 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, pDigit p 0 (g l l') = 0) : P g := by
  have h6 : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ pDigit p 0 x = 0 := fun x => by rw [isUnit_iff_pDigit_zero, not_not]
  have : IsLocalHom (castHomDvd_pow_selfSucc_ne_zero p n) := ⟨fun x hx => (isUnit_iff_pDigit_zero x).2 ((pDigit_zero_eq_castHom x).trans_ne hx.ne_zero)⟩
  have := (castHomDvd_pow_selfSucc_ne_zero p n).domain_isLocalRing
  refine NSEq15.Eq10.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (h6 _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := zMod_pow_add_one_dvd ((h6 c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using updateRow_add_mul_smul hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := updateRow_add_mul_smul (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end Sec128

def absInftyEq {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def absInftyEqGtAbs {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem isUniform20 {p q : ℕ} [NeZero q] {E₁ E₂ : Omega → ZMod q} (h : IsUniform (paired E₁ E₂)) (s : OnePoint (ZMod p)) :
    IsUniform (paired (absInftyEq E₁ E₂ s) (absInftyEqGtAbs E₁ E₂ s)) ∧ FactorsThru (paired (absInftyEq E₁ E₂ s) (absInftyEqGtAbs E₁ E₂ s)) (paired E₁ E₂) ∧
      FactorsThru (paired E₁ E₂) (paired (absInftyEq E₁ E₂ s) (absInftyEqGtAbs E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      paired (absInftyEq E₁ E₂ s) (absInftyEqGtAbs E₁ E₂ s) = e ∘ paired E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (cardDiv e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end CoreLib.ModP
