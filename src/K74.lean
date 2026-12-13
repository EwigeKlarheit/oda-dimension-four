import K73

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

variable (hm : T.card=3)
include hm

theorem across (hi : S.level i v = 0) (hk : k ∈ extra S i T v)
    (hi' : S.level i w = 0) (hj : j ∈ extra S i T w) (hne : j ≠ k) :
    S.row j (S.step v k) = 1 := by
  obtain ⟨l,hl,hv,_⟩ := L.base hi
  obtain ⟨u,hu,hu',he⟩ := L.change_label hi' hl
  have hj' : j ∈ extra S i T u := he.symm ▸ hj
  have hj₀ := (extra_iff.mp hj').1
  have hk₀ := (extra_iff.mp hk).1
  have hjp : 0 < S.level j v := by
    refine (S.level_nonneg _ _).lt_of_ne ?_
    exact fun h => hne (L.sole hm hi hk (extra_iff.mpr ⟨h.symm,(extra_iff.mp hj').2⟩))
  have hh := L.line hm hi hk (u.val-v.val)
    (by rw [map_sub,(S.level_zero _ _).mp hu,(S.level_zero _ _).mp hi,sub_self]) (by
      intro r hr
      have := L.fixed_label hi hu hl hv hu' r hr
      rw [map_sub];unfold level at this;omega)
  have hs := congrArg (S.row j) hh
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,map_sub,map_sub] at hs
  have hpos : 0 < S.row j (S.step v k) := by
    have hnn := S.level_nonneg k u
    unfold level at hk₀ hj₀ hjp hnn
    exact pos_of_mul_pos_right (by rw [← hs];omega) (by omega)
  obtain ⟨ha,hb⟩ := L.flat hi hk
  have hx := L.line hm hu hj' (S.step v k) ha hb
  have ha' := congrArg (S.row k) hx
  rw [S.coeff_unit hk₀,map_zsmul,zsmul_eq_mul,Int.cast_id] at ha'
  have hd : S.row j (S.step v k) ∣ (1:ℤ) := ⟨S.row k (S.step u j),by linarith⟩
  exact le_antisymm (Int.le_of_dvd (by norm_num) hd) hpos

end Collar

end Oda.Concrete.Smooth

