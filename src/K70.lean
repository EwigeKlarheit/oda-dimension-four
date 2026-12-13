import K69

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def Rest (i : I) := {j : I // j≠i}

instance {i : I} : Fintype (Rest i) := by classical unfold Rest;infer_instance

theorem rest_size (i : I) : Fintype.card (Rest i) < Fintype.card I := by
  apply Fintype.card_lt_of_injective_not_surjective (fun j : Rest i => j.val)
    Subtype.val_injective
  exact fun h=> by obtain ⟨j,hj⟩ := h i;exact j.property hj
namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

def spreadEdge (L : S.Collar i T) (R : S.Fresh i T)
    (u : ↥(S.spread i)) (g : Rest i) := (L.new_edges R u g.val).choose

def trim (L : S.Collar i T) (R : S.Fresh i T) : Smooth (S.spread i) (Rest i) where
  nonempty := by
    obtain ⟨x,hx⟩ := S.nonempty
    exact ⟨_,spread_mem S i ⟨x,hx⟩⟩
  row j := S.row j.val
  height j := S.height j.val
  exact_hull p := by
    rw [L.spread_hull R p]
    simp only [bank_real,sub_nonneg]
    exact ⟨fun h j => h _ j.property,fun h j hj => h ⟨j,hj⟩⟩
  touches j := by
    obtain ⟨v,hv⟩ := S.touches j.val
    exact ⟨⟨_,spread_mem S i v⟩,(sub_eq_zero.mp
      (warp_hold ((S.level_zero _ _).mpr hv) j.property)).symm⟩
  edge := L.spreadEdge R
  dual u j hj := ((L.new_edges R u j.val).choose_spec j.val j.property hj).1 rfl
  off u j k hj _ hn :=
    ((L.new_edges R u k.val).choose_spec j.val j.property hj).2 (fun e => hn (Subtype.ext e))
  separates u p ht := L.new_zero u p (fun j hj => ht ⟨j,hj⟩)

omit [Fintype I] in
theorem lower : 2≤T.card := by
  classical
  have h₀ := S.touches i
  obtain ⟨v,hv⟩ := h₀
  obtain ⟨j,hj,_⟩ := L.base ((S.level_zero _ _).mpr hv)
  obtain ⟨u,hu⟩ := S.touches j
  by_contra! hn
  have he := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,fun k hk =>
    Finset.card_le_one.mp (by omega : T.card ≤ 1) k hk j hj⟩
  have := L.sum u
  rw [he,Finset.sum_singleton,show S.sl j u=0 from (S.level_zero _ _).mpr hu] at this
  have h : 0≤S.sl i u := S.level_nonneg i u;omega

end Collar

end Oda.Concrete.Smooth

