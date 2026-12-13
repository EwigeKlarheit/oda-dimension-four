import P3

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LowChart
variable (L : S.LowChart i t w H P Q J) (F : Frame S i j h k v w H)
include L F

variable {u y : V}

/-- A collapsed axis which nevertheless has positive H cannot occur
at layer one. If the k-axis has zero H, its slope must be negative,
and the actual extra row of the triangle removes it from this layer. -/
theorem omit_collapsed (one : t=1)
    (T : S.Triangle v u y i j g h k 1 c d)
    (hj : 0 < H (S.step v j)) (hh : 0 < H (S.step v h)) :
    P (S.step v j) + Q (S.step v j) ≤ 1 := by
  apply (L.thin F ?_).1
  intro x hx h1
  have he := L.eval F H hx
  have nn := (S.sl_iff _).mp hx.1
  by_contra hn
  have hi := hx.2.trans one
  have h₀ := nn j
  have h₂ := nn h
  have h₃ := nn k
  have a := le_mul_of_one_le_right h₀ hj
  have b := le_mul_of_one_le_right h₂ hh
  have e := mul_nonneg h₃ (F.pos _ F.board.ik.symm)
  have hz : S.sl h x = 0 := by omega
  have hbound := T.bound (s:=S.sl j x) (t:=1) (a:=0) (b:=S.sl k x)
    ⟨x,hx.1,hi,rfl,hz,rfl⟩
  rw [mul_zero] at hbound
  have hd : 0 ≤ d := by
    by_contra! hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le h₃
    omega
  have hk : 1 ≤ H (S.step v k) := by
    apply (L.axis F.rotate.rotate ?_).1
    rw [one]
    obtain ⟨y,hy,h1',h2',h3',h4'⟩ := T.swap.one_cost (t:=1) (s:=0) (by decide) (by decide) (by omega)
    exact ⟨y,hy,h1',h3',h2',h4'⟩
  have := le_mul_of_one_le_right h₃ hk
  have j1 : S.sl j x = 1 := by omega
  have k0 : S.sl k x = 0 := by omega
  rw [j1,k0,mul_zero] at hbound
  omega

theorem no_transfer (one : t=1)
    (T : S.Triangle v u y i j g h k 1 c d)
    (hj : 0 < J (S.step v j)) (hm : J (S.step v h) ≤ J (S.step v j)) :
    c * J (S.step v j) + J (S.step v h) ≤ 0 := by
  by_contra! hl
  have hc : 0 ≤ c := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right (show c ≤ -1 by omega) hj.le
    omega
  have ph : S.Pos i j h k t 0 1 0 := by
    rw [one];exact T.one_cost (by decide) (by decide) (by omega)
  have pc : S.Pos i j h k t c 1 0 := by
    rw [one];exact T.one_cost (by decide) hc (by omega)
  have h₀ : 1 ≤ H (S.step v h) := by
    apply (L.axis F.rotate ?_).1
    obtain ⟨y,hy,h1',h2',h3',h4'⟩ := ph
    exact ⟨y,hy,h1',h3',h4',h2'⟩
  have h₁ := L.transfer_low F pc hl
  obtain ⟨a,ha,hi,ha₀,ha₁,ha₂⟩ := ph
  have hat : S.OnLayer i t a := ⟨ha,hi⟩
  have ea (R : L4 →+ ℤ) : R a - R w = R (S.step v h) := by
    rw [L.eval F R hat,ha₀,ha₁,ha₂,one_mul,zero_mul,zero_mul,add_zero,zero_add]
  have s := L.strip a hat (by have := ea H; omega)
  obtain ⟨b,hb,hi',hb₀,hb₁,hb₂⟩ := pc
  have hbt : S.OnLayer i t b := ⟨hb,hi'⟩
  have eb (R : L4 →+ ℤ) : R b - R w = c * R (S.step v j) + R (S.step v h) := by
    rw [L.eval F R hbt,hb₀,hb₁,hb₂,one_mul,zero_mul,add_zero]
  have gain := L.gain b hbt (by have := eb J; omega)
  have hu : 0 < H (S.step v j) := by
    by_contra! h
    have : H (S.step v j) = 0 := by have := F.pos _ F.board.ij.symm; omega
    have he := eb H
    rw [this,mul_zero] at he
    have := L.strip b hbt (by omega)
    omega
  have up := L.omit_collapsed F one T hu h₀
  have ppos : 0 < P (S.step v j) := pos_of_mul_pos_right
    (show 0 < c * P (S.step v j) by have := eb P; have := ea P; omega) hc
  have qpos : 0 < Q (S.step v j) := pos_of_mul_pos_right
    (show 0 < c * Q (S.step v j) by have := eb Q; have := ea Q; omega) hc
  omega

end LowChart

end Oda.Concrete.Smooth
