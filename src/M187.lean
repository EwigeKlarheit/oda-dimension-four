import M186

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


def NearLip (S:Smooth V I) (i:I) (l:ℤ) (F:Tone) (x:L4):Prop:=
  x∈S.deck i l ∧ ∀y,S.sl i y=l→(∃z,Summit (S.deck i l) F z∧F y<F z)→F y≤F x

omit [Fintype I] in
theorem summit_curtain (h:Summit (S.deck i t) F x):S.NearLip i t F x:=
  ⟨h.1,fun _ _ ⟨_,hz,lt⟩=>lt.le.trans (h.2 _ hz.1)⟩

namespace Roof
variable (D:S.Roof v i j h k F)
include D

theorem curtain (hx:Turns (S.deck i 0) U r F)
    (hy:Turns (S.deck i 1) U s F)
    (A:Orders (crown (S.deck i 0) F) U r G) (E:Orders (crown (S.deck i 1) F) U s (-G))
    (hl:t=0∨t=1) (hd:x∈S.shelf i j t):S.NearLip i t F x:=
  ⟨S.shelf_deck _ _ _ hd,fun _ h ⟨_,H,e⟩=>D.pad hx hy A E hl h H e hd⟩

theorem margin (R:S.Outside z i):
    F z < F v + F v + F (S.step v i)+2*F (S.step v j):=by
  have h₀:S.sl i (z-v.val)=1:=by rw[S.sl_sub,R.one,show S.sl i v=0 from D.i0];rfl
  obtain ⟨a,b,c⟩:=D.walls R
  have h₁:S.sl j (z-v.val)=S.D z j:=by rw[S.sl_sub,show S.sl j v=0 from D.j0,sub_zero]
  have h₂:S.sl h (z-v.val)=S.D z h:=by rw[S.sl_sub,show S.sl h v=0 from D.h0,sub_zero]
  have h₃:S.sl k (z-v.val)=S.D z k:=by rw[S.sl_sub,show S.sl k v=0 from D.k0,sub_zero]
  have e:=D.pitch F (z-v.val)
  rw[map_sub,h₀,h₁,h₂,h₃,Int.cast_one] at e
  linarith only [e,mul_neg_of_pos_of_neg
      (show (0:ℝ)<S.D z j-2 by exact_mod_cast (by omega:0<S.D z j-2)) D.down,
    mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg (show 0≤S.D z h by omega)) D.flat,
    mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg (show 0≤S.D z k by omega)) D.last]

theorem crown_gap (R:S.Outside z i) (hx:Summit (S.deck i 0) F x)
    (hy:Summit (S.deck i 1) F y): F z<F x+F y:=by
  rw[D.roof_eq (.inl rfl) hx,D.roof_eq (.inr rfl) hy,Int.cast_zero,Int.cast_one]
  linarith only [D.margin R,D.down]

theorem shelf_gap (R:S.Outside z i) (hx:Turns (S.deck i 0) U r F)
    (hy:Turns (S.deck i 1) U s F)
    (A:Orders (crown (S.deck i 0) F) U r G) (E:Orders (crown (S.deck i 1) F) U s (-G))
    (hp:x∈S.shelf i j 0) (hq:y∈S.shelf i j 1): F z<F x+F y:=by
  have n:= (D.facets hx hy A E).2
  have b:S.sl j x≤1:=by rcases hp with h|h <;> have :=h.2.2 <;> omega
  have c:S.sl j y≤1:=by rcases hq with h|h <;> have :=h.2.2 <;> omega
  rw[n _ _ (S.shelf_deck _ _ _ hp),n _ _ (S.shelf_deck _ _ _ hq),Int.cast_zero,Int.cast_one]
  linarith only [D.margin R,mul_le_mul_of_nonpos_right (show (S.sl j x:ℝ)≤1 by exact_mod_cast b) D.down.le,
    mul_le_mul_of_nonpos_right (show (S.sl j y:ℝ)≤1 by exact_mod_cast c) D.down.le]
end Roof

end Oda.Concrete.Smooth

