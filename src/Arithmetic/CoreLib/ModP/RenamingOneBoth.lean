module

public import Arithmetic.CoreLib.ModP.BasisVec
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSEqvIsFlat
variable {q : ℕ} {Γ Δ : Type}

theorem permute_mul_eq_permute (g g' : Ren) (Z : Omega → Γ) : permute (g * g') Z = permute g (permute g' Z) := rfl

theorem coordIdx_eq_coordIdx_iff_eq {a b : ℕ} : coordIdx q a = coordIdx q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem evens_ne_eqGt (a b : ℕ) : evens a ≠ eqGtMul b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem mem_rangeImage_iff_lt_coordIdx {ι : ℕ ↪ ℕ} {d : ℕ} {n : CoordIdx} : n ∈ rangeImageEq q ι d ↔ ∃ l < d, coordIdx q (ι l) = n := by
  simp [rangeImageEq]
theorem coordIdx_eqGt_not_mem_rangeImage_evens (d l : ℕ) : coordIdx q (eqGtMul l) ∉ rangeImageEq q evens d := fun h =>
  let ⟨m, _, e⟩ := mem_rangeImage_iff_lt_coordIdx.1 h
  evens_ne_eqGt m l (coordIdx_eq_coordIdx_iff_eq.1 e)
theorem disjoint_rangeImage {ι : ℕ ↪ ℕ} {I : Finset CoordIdx} (h : ∀ l, coordIdx q (ι l) ∉ I) (d : ℕ) : Disjoint I (rangeImageEq q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := mem_rangeImage_iff_lt_coordIdx.1 hn; e ▸ h l
theorem disjoint_rangeImage_evens_rangeImage (d d' : ℕ) : Disjoint (rangeImageEq q evens d) (rangeImageEq q eqGtMul d') := disjoint_rangeImage (coordIdx_eqGt_not_mem_rangeImage_evens d) d'

theorem dependsOn_coordOf_set_coordIdx {I : Finset CoordIdx} {l : ℕ} (h : coordIdx q l ∈ I) : DependsOn (coordOf q l) (I : Set CoordIdx) :=
  fun _ _ e => by rw [coordOf, coordOf, e _ h]

theorem eq159 (hq : 2 ≤ q) {g g' : Ren} {I : Finset CoordIdx} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, coordIdx q l = n ∧ permute g (coordOf q l) = permute g' (coordOf q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have statement_eq : Setoid.ker (coordOf q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [oneEq_coordIdx_coordOf hq l] at statement_eq
    exact NeZeroImp.ofCoords_iff_mem_eq.1 statement_eq _ (Finset.mem_singleton_self _)
  · exact (NeZeroImp.offPart_iff_not_mem_eq.1 (hg.inv2.1 ω) n hn).trans (NeZeroImp.offPart_iff_not_mem_eq.1 (hg'.inv2.1 ω) n hn).symm

theorem permute_linForm_eq_gt {ι : ℕ ↪ ℕ} {g : Ren} {a : ℕ →₀ ZMod q} {f : ℕ → Omega → ZMod q}
    (h : ∀ l ∈ a.support, permute g (coordOf q (ι l)) = f l) :
    permute g (linForm q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem isUniform_paired4 [Fintype Γ] [Fintype Δ] {A : Omega → Γ} {B : Omega → Δ} (h : IsUniform (paired A B)) : IsUniform (paired B A) :=
  let ⟨hA, hB, hi⟩ := isUniform_paired_iff_isUniform.1 h
  isUniform_paired_iff_isUniform.2 ⟨hB, hA, hi.symm⟩
theorem isUniform_eq_gt4 [Fintype Γ] [AddCommGroup Γ] {A B : Omega → Γ} (h : IsUniform (paired A B)) :
    IsUniform (paired (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := isUniform_paired_iff_isUniform.1 h
  let ⟨hA', hi'⟩ := hi.eq_gt hA Equiv.addRight
  isUniform_paired_iff_isUniform.2 ⟨hA', hB, hi'⟩
theorem eqGt32 [Fintype Γ] {A B : Omega → Γ} (hA : IsUniform A) (hB : IsUniform B) : EqGt A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset CoordIdx := (s.image fun l => coordIdx q (evens l)) ∪ s.image fun l => coordIdx q (eqGtMul l)
theorem mem_both_iff_exists {s : Finset ℕ} {n : CoordIdx} : n ∈ both q s ↔ ∃ l ∈ s, coordIdx q (evens l) = n ∨ coordIdx q (eqGtMul l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem permute_coordOf_eq_coordOf {g : Ren} {I : Finset CoordIdx} (hg : Renaming g.1 I) {l : ℕ} (h : coordIdx q l ∉ I) :
    permute g (coordOf q l) = coordOf q l :=
  Renaming.permute_eq4 hg (Finset.disjoint_singleton_right.2 h) (dependsOn_coordOf_set_coordIdx (Finset.mem_singleton_self _))

def RenamingOneBoth (q : ℕ) (s : Finset ℕ) (σ : Ren) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  permute σ (coordOf q (evens l)) = (fun ω => coordOf q (evens l) ω + coordOf q (eqGtMul l) ω) ∧ permute σ (coordOf q (eqGtMul l)) = coordOf q (eqGtMul l)
theorem struct_iff_renamingOne_pow {p j d : ℕ} {σ : Ren} : Struct5 p j d σ ↔ RenamingOneBoth (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [Struct5, RenamingOneBoth, Finset.mem_range]
  rfl

theorem isUniform_paired_eq_gt_coordOf_evens_eq [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    IsUniform (paired (fun ω (l : s) => coordOf q (evens l) ω) fun ω (l : s) => coordOf q (eqGtMul l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => coordOf q (ι l) ω)
      ((s.image fun l => coordIdx q (ι l) : Finset CoordIdx) : Set CoordIdx) := fun ι _ _ e =>
    funext fun l => dependsOn_coordOf_set_coordIdx (Finset.mem_image_of_mem (fun l => coordIdx q (ι l)) l.2) e
  refine isUniform_paired_iff_isUniform.2 ⟨isUniform_eq_gt_coordOf2 hq ((Function.Embedding.subtype _).trans evens),
    isUniform_eq_gt_coordOf2 hq ((Function.Embedding.subtype _).trans eqGtMul), indep11 (dep evens) (dep eqGtMul) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact evens_ne_eqGt a b (coordIdx_eq_coordIdx_iff_eq.1 e).symm

theorem renamingOne [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, RenamingOneBoth q s σ := by
  have E : ∀ l : s, DependsOn (coordOf q (evens l)) (both q s : Set CoordIdx) := fun l =>
    dependsOn_coordOf_set_coordIdx (mem_both_iff_exists.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (coordOf q (eqGtMul l)) (both q s : Set CoordIdx) := fun l =>
    dependsOn_coordOf_set_coordIdx (mem_both_iff_exists.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (eqGt32 (isUniform_paired_eq_gt_coordOf_evens_eq hq s) (isUniform_eq_gt4 (isUniform_paired_eq_gt_coordOf_evens_eq hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace RenamingOneBoth
variable {s t : Finset ℕ} {σ σ' : Ren}

theorem permute_linForm_evens_eq (h : RenamingOneBoth q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    permute σ (linForm q evens a) = fun ω => linForm q evens a ω + linForm q eqGtMul a ω := by
  rw [permute_linForm_eq_gt fun l hl => (h.2 l (ha hl)).1]
  simp only [linForm, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem permute_linForm_eqGt_eq (h : RenamingOneBoth q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : permute σ (linForm q eqGtMul a) = linForm q eqGtMul a :=
  permute_linForm_eq_gt fun l hl => (h.2 l (ha hl)).2
end RenamingOneBoth

theorem permute_coordOf_eq_linForm (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : carrierEqAbsAtTopSingle (ZMod q)) (l : ℕ) :
    permute (fn258 q ι g) (coordOf q (ι l)) = linForm q ι (g.1 (Finsupp.single l 1)) := by
  rw [← linForm_single_one_eq, permute_linForm_eq_linForm_one ι hq]

theorem RenamingOneBoth.eq562 (hq : 2 ≤ q) {d : ℕ} {σ : Ren} (h : RenamingOneBoth q (Finset.range d) σ) {g : carrierEqAbsAtTopSingle (ZMod q)}
    (hg : carrierEqAbsAtTopSingle.Within g d) : σ * (fn258 q evens g * fn258 q eqGtMul g) = fn258 q evens g * fn258 q eqGtMul g * σ := by
  have h6 := renaming_one_rangeImage evens hq hg
  have h8 := renaming_one_rangeImage eqGtMul hq hg
  have r : Renaming (fn258 q evens g * fn258 q eqGtMul g).1 (both q (Finset.range d)) :=
    (h6.mono Finset.subset_union_left).mul (h8.mono Finset.subset_union_right)
  have h9 : ∀ l < d, permute (fn258 q evens g * fn258 q eqGtMul g) (coordOf q (evens l)) = linForm q evens (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [permute_mul_eq_permute, Renaming.permute_eq4 h8 (disjoint_rangeImage_evens_rangeImage d d).symm (dependsOn_coordOf_set_coordIdx (mem_rangeImage_iff_lt_coordIdx.2 ⟨l, hl, rfl⟩)),
        permute_coordOf_eq_linForm hq]
  have h10 : ∀ l < d, permute (fn258 q evens g * fn258 q eqGtMul g) (coordOf q (eqGtMul l)) = linForm q eqGtMul (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [permute_mul_eq_permute, permute_coordOf_eq_linForm hq, Renaming.permute_eq4 h6 (disjoint_rangeImage_evens_rangeImage d d) (dependsOn_linForm_rangeImage_set eqGtMul (hg.2 l hl))]
  refine eq159 hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := mem_both_iff_exists.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [permute_mul_eq_permute, h9 l hl', h.permute_linForm_evens_eq (hg.2 l hl'), permute_mul_eq_permute _ σ, (h.2 l hl).1, ← h9 l hl', ← h10 l hl']
    rfl
  · rw [permute_mul_eq_permute, h10 l hl', h.permute_linForm_eqGt_eq (hg.2 l hl'), permute_mul_eq_permute _ σ, (h.2 l hl).2, h10 l hl']

def aux27 (q d : ℕ) (n : CoordIdx) : CoordIdx :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem aux_coordIdx_evens_eq {d l : ℕ} (h : l < d) : aux27 q d (coordIdx q (evens l)) = coordIdx q (eqGtMul l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem aux_coordIdx_eqGt_eq {d l : ℕ} (h : l < d) : aux27 q d (coordIdx q (eqGtMul l)) = coordIdx q (evens l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem aux_one_eq_one (d : ℕ) (n : CoordIdx) : (aux27 q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show aux27 q d n = _ from ite_eq_left h]
  · rw [show aux27 q d n = _ from ite_eq_right h]
theorem aux_eq {d : ℕ} {n : CoordIdx} (h : n ∉ both q (Finset.range d)) : aux27 q d n = n := by
  refine ite_eq_right fun hn => h (mem_both_iff_exists.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem involutive_aux (q d : ℕ) : Function.Involutive (aux27 q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := mem_both_iff_exists.1 hn <;> rw [Finset.mem_range] at hl
    · rw [aux_coordIdx_evens_eq hl, aux_coordIdx_eqGt_eq hl]
    · rw [aux_coordIdx_eqGt_eq hl, aux_coordIdx_evens_eq hl]
  · rw [aux_eq hn, aux_eq hn]

theorem carrierEq_zMod_within_imp (hq : 2 ≤ q) (d : ℕ) : ∃ τ : Ren,
    (∀ g : carrierEqAbsAtTopSingle (ZMod q), carrierEqAbsAtTopSingle.Within g d → τ * fn258 q evens g = fn258 q eqGtMul g * τ) ∧ ∀ l < d,
      (ofCoords {coordIdx q (evens l)}).move τ.1 = ofCoords {coordIdx q (eqGtMul l)} ∧ (offPart {coordIdx q (evens l)}).move τ.1 = offPart {coordIdx q (eqGtMul l)} := by
  obtain ⟨t, ht, fn158, move⟩ := renaming_and_eq_and (involutive_aux q d).toPerm
    (fun n => congrArg (· + 2) (aux_one_eq_one d n)) _ fun _ => aux_eq
  let τ : Ren := ⟨t, _, ht⟩
  have co : ∀ {a b}, aux27 q d (coordIdx q a) = coordIdx q b → permute τ (coordOf q a) = coordOf q b := fun {a b} e => funext fun ω => by
    have := fn158 (t.symm ω) (coordIdx q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have h6 := renaming_one_rangeImage evens hq hg
    have h8 := renaming_one_rangeImage eqGtMul hq hg
    refine eq159 hq (ht.mul (h6.mono Finset.subset_union_left)) ((h8.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := mem_both_iff_exists.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [permute_mul_eq_permute, permute_mul_eq_permute, co (aux_coordIdx_evens_eq hl), permute_coordOf_eq_linForm hq, permute_coordOf_eq_linForm hq]
      exact permute_linForm_eq_gt fun m hm => co (aux_coordIdx_evens_eq (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [permute_mul_eq_permute, permute_mul_eq_permute, permute_coordOf_eq_coordOf h6 (coordIdx_eqGt_not_mem_rangeImage_evens d l), co (aux_coordIdx_eqGt_eq hl),
        Renaming.permute_eq4 h8 (disjoint_rangeImage_evens_rangeImage d d).symm (dependsOn_coordOf_set_coordIdx (mem_rangeImage_iff_lt_coordIdx.2 ⟨l, hl, rfl⟩))]
  · have := move {coordIdx q (evens l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, aux_coordIdx_evens_eq hl] at this

end CoreLib.ModP.NSEqvIsFlat
