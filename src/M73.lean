import M72

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def Pane.atBit (P:Pane X n t) (r s:ℤ) : α :=
  if r≤0 then (if s≤0 then P.a else P.c)
  else (if s≤0 then P.b else P.d)

theorem Pane.on (P:Pane X n t) (r s:ℤ) : n (X (P.atBit r s))=t:=by
  unfold Pane.atBit
  split <;> split <;> first | exact P.block.one | exact P.block.two | exact P.block.three | exact P.block.four

theorem Pane.excess (P:Pane X n t) (r s:ℤ) (p:L4→+ℤ)
    (h:∀l,l≠P.atBit r s→p (X l)<p (X (P.atBit r s))) :
    p (X (P.atBit r s))≤p (X P.a+r • P.e+s • P.f):=by
  have he:p P.e=p (X P.b)-p (X P.a):=map_sub _ _ _
  have hf:p P.f=p (X P.c)-p (X P.a):=map_sub _ _ _
  have hd:=congrArg p P.corner;rw[map_add,map_add] at hd
  rw [map_add,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]
  unfold atBit at h ⊢
  by_cases hr:r≤0
  · rw[if_pos hr] at h ⊢
    by_cases hs:s≤0
    · rw[if_pos hs] at h ⊢
      have :=h _ P.block.ab.symm;have :=h _ P.block.ac.symm
      have := mul_nonneg_of_nonpos_of_nonpos hr (show p P.e≤0 by omega)
      have := mul_nonneg_of_nonpos_of_nonpos hs (show p P.f≤0 by omega)
      omega
    rw[if_neg hs] at h ⊢
    have :=h _ P.block.cd.symm;have :=h _ P.block.ac
    have := mul_nonneg_of_nonpos_of_nonpos hr (show p P.e≤0 by omega)
    have := mul_le_mul_of_nonneg_right (show 1≤s by omega) (show 0≤p P.f by omega)
    omega
  rw[if_neg hr] at h ⊢
  by_cases hs:s≤0
  · rw[if_pos hs] at h ⊢
    have :=h _ P.block.ab;have :=h _ P.block.bd.symm
    have := mul_le_mul_of_nonneg_right (show 1≤r by omega) (show 0≤p P.e by omega)
    have := mul_nonneg_of_nonpos_of_nonpos hs (show p P.f≤0 by omega)
    omega
  rw[if_neg hs] at h ⊢
  have :=h _ P.block.cd;have :=h _ P.block.bd
  have := mul_le_mul_of_nonneg_right (show 1≤r by omega) (show 0≤p P.e by omega)
  have := mul_le_mul_of_nonneg_right (show 1≤s by omega) (show 0≤p P.f by omega)
  omega

end Oda.Concrete.Smooth

