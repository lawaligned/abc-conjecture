module

public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2

@[expose] public section

open Finsupp
noncomputable section
namespace CoreLib.ModP.NSEq15
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem coordIdx_eq_coordIdx_iff_eq {l l' : ℕ} : coordIdx q l = coordIdx q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx (hq : 2 ≤ q) {l : ℕ} {ω ω' : Omega} : coordOf q l ω = coordOf q l ω' ↔ ω (coordIdx q l) = ω' (coordIdx q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [coordOf, coordOf, h]⟩
  have lt : ∀ ω : Omega, (ω (coordIdx q l) : ℕ) < q := fun ω => (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : Omega) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => coordOf q (ι l) ω
theorem one_single_eq (ω : Omega) (l : ℕ) : ev q ι ω (single l 1) = coordOf q (ι l) ω := by simp [ev]
theorem eq152 {ω ω' : Omega} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (coordIdx q (ι l)) = ω' (coordIdx q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [coordOf, h l hl]

open Classical in
def fn185 (ω : Omega) (x : ℕ → ZMod q) : Omega := fun n =>
  if h : ∃ l, coordIdx q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem eq288 (ω : Omega) (x : ℕ → ZMod q) {n : CoordIdx} (h : ∀ l, coordIdx q (ι l) ≠ n) : fn185 ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem coordOf_eq2 (hq : 2 ≤ q) (ω : Omega) (x : ℕ → ZMod q) (l : ℕ) : coordOf q (ι l) (fn185 ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', coordIdx q (ι l') = coordIdx q (ι l) := ⟨l, rfl⟩
  have size : Alphabet.size (coordIdx q (ι l)) = q := Nat.sub_add_cancel hq
  rw [coordOf, fn185, dite_eq_left h, ι.injective (coordIdx_eq_coordIdx_iff_eq.1 h.choose_spec), Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem eq138 (hq : 2 ≤ q) {ω ω' : Omega} (h : ∀ l, coordOf q (ι l) ω = coordOf q (ι l) ω')
    (h' : ∀ n, (∀ l, coordIdx q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, coordIdx q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : Omega) : Omega := fn185 ι ω fun l => ev q ι ω (f (single l 1))
theorem pull_eq (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : Omega) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [one_single_eq, pull, coordOf_eq2 ι hq]
theorem pull_one_end_zMod (hq : 2 ≤ q) (ω : Omega) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  eq138 ι hq (fun l => by rw [← one_single_eq, pull_eq ι hq, Module.End.one_apply, one_single_eq]) fun _ => eq288 ι _ _
theorem pull_mul_eq_pull (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : Omega) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine eq138 ι hq (fun l => ?_) fun n hn => ?_
  · rw [← one_single_eq, ← one_single_eq, pull_eq ι hq, pull_eq ι hq, pull_eq ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, eq288 ι _ _ hn, eq288 ι _ _ hn, eq288 ι _ _ hn]

def actOn (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm Omega where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← pull_mul_eq_pull ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_one_end_zMod ι hq ω
      right_inv ω := by rw [← pull_mul_eq_pull ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_one_end_zMod ι hq ω }
  map_one' := Equiv.ext (pull_one_end_zMod ι hq)
  map_mul' g h := Equiv.ext (pull_mul_eq_pull ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem actOn_symm_eq2 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : Omega) (a : ℕ →₀ ZMod q) :
    ev q ι ((actOn ι hq g).symm ω) a = ev q ι ω (g a) := pull_eq ι hq _ ω a
theorem actOn_symm_eq (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : Omega) {n : CoordIdx}
    (h : ∀ l, coordIdx q (ι l) ≠ n) : (actOn ι hq g).symm ω n = ω n :=
  eq288 ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem renaming_image_eq_gt (hq : 2 ≤ q) {π : Equiv.Perm Omega} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (fn90 : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, coordIdx q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (field35 : ∀ l ∉ T, g (single l 1) = single l 1) (imp2 : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => coordIdx q (ι l)) := by
  refine Renaming.inv2 (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, coordIdx q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx hq).1 ?_
      rw [← one_single_eq, fn90, field35 l fun hl => hn (Finset.mem_image_of_mem _ hl), one_single_eq]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx hq).1 ?_
    rw [← one_single_eq, ← one_single_eq, fn90, fn90]
    exact eq152 ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (imp2 l hl hk)⟩

end CoreLib.ModP.NSEq15
