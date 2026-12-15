module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib.NSAux9
universe u
open LatticeSystem LatticeSystem.Sub FinSystem

section Elements
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι : Type} [Fintype ι]

theorem mapEnd_le_mapEnd (f : M.carrierEqAbsExistsMemMul_mem') {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  (galoisConnection_mapEnd_eq_oneComap f).monotone_l h

theorem mapEnd_sub_eq_mapEnd (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.carrierEqAbsExistsMemMul_mem', A.mapEnd (-g) ≤ A.mapEnd g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.mapEnd g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem top_sub_mapEnd_mul_le_top_sub (f g : M.carrierEqAbsExistsMemMul_mem') : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul_eq_mapEnd]
  exact mapEnd_le_mapEnd f le_top

theorem top_sub_unit_mapEnd_eq_bot_iff {f : M.carrierEqAbsExistsMemMul_mem'} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero_eq_bot ⊤⟩
  exact congrFun (mem_bot_sub_one_iff_eq_zero.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem top_sub_mapEnd_eq (f : M.carrierEqAbsExistsMemMul_mem') : (⊤ : M.Sub ι).mapEnd f = ((⊤ : M.Sub Unit).mapEnd f).pow ι := by
  rw [← pow_mapEnd_eq_mapEnd, pow_top_sub_unit_eq_top]

theorem one_eq2 {e : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem one_eq_zero3 {e e' : M.carrierEqAbsExistsMemMul_mem'} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem top_sub_mapEnd_add {e e' : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) (h6 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).mapEnd (e + e') = (⊤ : M.Sub ι).mapEnd e ⊔ (⊤ : M.Sub ι).mapEnd e' ∧
      (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = ⊥ := by
  refine ⟨le_antisymm (mapEnd_add_le_mapEnd e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => mem_bot_sub_one_iff_eq_zero.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using top_sub_mapEnd_mul_le_top_sub (ι := ι) (e + e') e
  · simpa only [add_mul, h6, h, zero_add] using top_sub_mapEnd_mul_le_top_sub (ι := ι) (e + e') e'
  · exact (one_eq2 he hx.1 i).symm.trans (one_eq_zero3 h hx.2 i)

theorem oneComap_bot_eq_bot {f : M.carrierEqAbsExistsMemMul_mem'} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ oneComapCompLeft f ⊥ = ⊥ :=
  bot_unique fun _ hx => mem_bot_sub_one_iff_eq_zero.2 <| funext fun i =>
    hf ((congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_oneComap_one_iff.1 hx.2)) i).trans (map_zero f.1).symm)

theorem mem_one_iff_inr (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.carrierEqAbsExistsMemMul_mem', ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have statement_eq : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact statement_eq ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem map_eq9 (f : M.carrierEqAbsExistsMemMul_mem') : (fn106 f).map (selMat R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => mem_map_selMat_one.2 ⟨Sum.elim y fun _ => f.1 (y ()), mem_one_iff_inr_eq_one.2 rfl, rfl⟩

theorem map_selMat_inl_eq (f g : M.carrierEqAbsExistsMemMul_mem') :
    (fn106 f ⊓ fn106 g).map (selMat R Sum.inl) = (⊥ : M.Sub Unit).oneComapCompLeft (f - g) := by
  refine Sub.ext fun y => mem_map_selMat_one.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_bot_sub_one_iff_eq_zero.2 (funext fun _ => sub_eq_zero.2 ((mem_one_iff_inr_eq_one.1 hx.1).symm.trans (mem_one_iff_inr_eq_one.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨mem_one_iff_inr_eq_one.2 rfl, mem_one_iff_inr_eq_one.2
      (sub_eq_zero.1 (congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_oneComap_one_iff.1 hy)) ()))⟩, rfl⟩
end Elements

section Sec117
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι : Type} [Fintype ι]

theorem dimOf_le_dimOf_add_dimOf (A B : M.Sub ι) : dimOf (A ⊔ B) ≤ dimOf A + dimOf B := by
  linarith [dimOf_add_dimOf_eq_dimOf_add_dimOf A B, zero_le_dimOf (A ⊓ B)]

theorem dimOf_eq_mapEnd_le_dimOf (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (S : M.Sub ι) : dimOf (M := M) (S.mapEnd f) ≤ dimOf S := by
  linarith [dimOf_eq_dimOf_mapEnd_sub_add_dimOf f S, zero_le_dimOf (M := M) (S ⊓ oneComapCompLeft f ⊥)]

theorem dimOf_eq_mapEnd_eq {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : Function.Injective f.1) (S : M.Sub ι) :
    dimOf (M := M) (S.mapEnd f) = dimOf S := by
  rw [dimOf_eq_dimOf_mapEnd_sub_add_dimOf f S, oneComap_bot_eq_bot hf, dimOf_bot_sub_eq, add_zero]

theorem mem_one_iff_inr_eq_one_inl (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : dimOf (Γ.map (selMat R Sum.inl) : M.Sub Unit) = M.totalOf)
    (h₂ : dimOf Γ = M.totalOf) : ∃ f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have field49 : (Γ.map (selMat R Sum.inl) : M.Sub Unit) = ⊤ := ValLattice.eq_top6 (L := M.Sub Unit) h₁.ge
  have split := dimOf_eq_dimOf_map (selMat R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.pullback (selMat R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    ValLattice.eq_bot6 (L := M.Sub (Unit ⊕ Unit)) (by rw [eq_dimOf]; linarith)
  refine mem_one_iff_inr Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := mem_map_selMat_one.1 (field49.ge (mem_top_sub_one fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (mem_bot_sub_one_iff_eq_zero.1 (ker.le ⟨hx, mem_pullback_selMat_one.2 (mem_bot_sub_one_iff_eq_zero.2 (funext fun _ => h))⟩)) _

theorem dimOf_map_selMat_inl {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ fn106 f) :
    dimOf (G.map (selMat R Sum.inl) : M.Sub Unit) = dimOf G := by
  have ker : G ⊓ Sub.pullback (selMat R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_selMat_one.1 hx.2)) ()
    refine mem_bot_sub_one_iff_eq_zero.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [mem_one_iff_inr_eq_one.1 (h hx.1), fst, map_zero]; rfl)
  rw [dimOf_eq_dimOf_map (selMat R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, dimOf_bot_sub_eq, add_zero]

theorem dimOf_eq5 (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : dimOf (M := M) (fn106 f) = M.totalOf := by
  rw [← dimOf_map_selMat_inl le_rfl, map_eq9, FinSystem.totalOf]

theorem spread_eq_sub_unit (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : ModularVal.spread (L := M.Sub (Unit ⊕ Unit)) (fn106 f) (fn106 g) =
    2 * dimOf ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have meet := dimOf_map_selMat_inl (M := M) (inf_le_left : fn106 f ⊓ fn106 g ≤ fn106 f)
  have modular := dimOf_add_dimOf_eq_dimOf_add_dimOf (M := M) (fn106 f) (fn106 g)
  have rank := dimOf_eq_dimOf_mapEnd_sub_add_dimOf (f - g) (⊤ : M.Sub Unit)
  rw [map_selMat_inl_eq] at meet
  rw [dimOf_eq5, dimOf_eq5, FinSystem.totalOf] at modular
  rw [top_inf_eq] at rank
  rw [ModularVal.spread, eq_dimOf, eq_dimOf]
  linarith

theorem rel_mapEnd_sub_mapEnd_le (f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (S : M.Sub ι) : ModularVal.rel (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤
    Fintype.card ι * dimOf ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have le : S.mapEnd f ≤ S.mapEnd g ⊔ (⊤ : M.Sub ι).mapEnd (f - g) := by
    have := mapEnd_add_le_mapEnd g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (mapEnd_le_mapEnd _ le_top) _)
  have := (dimOf_le_dimOf2 (M := M) (sup_le le le_sup_left)).trans (dimOf_le_dimOf_add_dimOf _ _)
  rw [top_sub_mapEnd_eq, dimOf_eq_pow_eq_card_mul_dimOf] at this
  rw [ModularVal.rel_eq_sub, eq_dimOf, eq_dimOf]
  linarith

theorem aux363 (f : ℕ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dimOf (Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', Tendsto (fun n => dimOf (Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := ModularVal.aux363 (L := M.Sub (Unit ⊕ Unit)) (fun n => fn106 (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [spread_eq_sub_unit (f m) (f n), hN m hm n hn]
  have length : dimOf Γ = M.totalOf := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [eq_dimOf, dimOf_eq5] using ModularVal.abs_sub_abs_le3 (L := M.Sub _) (fn106 (f n)) Γ
  have field49 : dimOf (Γ.map (selMat R Sum.inl) : M.Sub Unit) = M.totalOf := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (spread_map_sub_map (selMat R Sum.inl) _ Γ))).symm
    rw [map_eq9]
    exact ModularVal.abs_sub_abs_le3 (L := M.Sub Unit) ⊤ (Γ.map (selMat R Sum.inl))
  obtain ⟨g, hg⟩ := mem_one_iff_inr_eq_one_inl Γ field49 length
  obtain rfl : Γ = fn106 g := Sub.ext fun x => (hg x).trans mem_one_iff_inr_eq_one.symm
  simp only [spread_eq_sub_unit] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end Sec117

end CoreLib.NSAux9
