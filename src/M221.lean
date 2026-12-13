import M220

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}

theorem Curb.color [Fintype α] (L:Curb B P Q ξ) (A:S.Team z i B N T X) (R:S.Outside z i)
    {δ:Bool} (hx:S.Zone z i δ (embed x)) (he:n x≤t):
    ∃r l h j:ℤ, Rounded Q x (X P.a+r • P.e+l • P.f) (t+1-n x) h j ∧
      (highBit l ^^ (!ξ)) ≠ δ:=by
  have g: -m=n:=by rw[L.row,neg_neg]
  have b: - (s+1)=t:=by rw[L.base];omega
  have k:=L.mirror;have D:=k.D
  have e:=L.low
  have eq:m x=s+(t+1-n x):=by rw[L.row,L.base,AddMonoidHom.neg_apply];omega
  clear L k
  revert P;rw[←g,←b]
  intro P e
  obtain ⟨h,j,r,l,H,ne⟩:=A.colored (A.card R) Q D P (m:=- (s+1)+1-(-m) x)
    (by rw[g,b];omega) hx (by rw[g,b];exact eq)
  refine ⟨r,l,h,j,H,?_⟩
  unfold Pane.atBit at ne
  by_cases hl:l≤0
  · rw[if_pos hl,if_pos hl] at ne
    rw[(highBit_neg l).mpr hl,Bool.false_xor]
    split at ne <;> first | rwa [e.1] at ne | rwa [e.2.1] at ne
  rw[if_neg hl,if_neg hl] at ne
  rw[(highBit_pos l).mpr (by omega),Bool.true_xor,Bool.not_not]
  split at ne <;> first | rwa [e.2.2.1] at ne | rwa [e.2.2.2] at ne

theorem Curb.strip [Fintype α] (L:Curb B P Q ξ) (A:S.Team z i B N T X) (R:S.Outside z i)
    {δ:Bool} (hx:S.Zone z i δ (embed x)) (he:n x≤t)
    (h₁:p P.e=0) (h₂:p P.f=1) (h₃:p Q.e=0)
    (h₄:(p Q.f=1 ∧ p (X Q.a)=p (X P.a)) ∨ (p Q.f= -1 ∧ p (X Q.a)=p (X P.a)+1)):
    (highBit (p x-p (X P.a)) ^^ (!ξ)) ≠ δ:=by
  obtain ⟨r,l,h,j,H,ne⟩:=L.color A R hx he
  have e:=congrArg p H.eq
  simp only [map_add,map_zsmul] at e
  simp only [zsmul_eq_mul,Int.cast_id,h₁,h₂,h₃,mul_zero,mul_one,add_zero] at e
  let k:=t+1-n x
  have hk:0<k:=H.size
  have hj:0≤j∧j<k:=H.two
  have f: (p x-p (X P.a)≤k*l)∧k*l<p x-p (X P.a)+k:=by
    change k*(p (X P.a)+l)=p x+(k-1)*p (X Q.a)+j*p Q.f at e
    rcases h₄ with ⟨hf,hh⟩|⟨hf,hh⟩ <;> rw[hf,hh] at e <;> constructor <;> linarith
  have h: highBit (p x-p (X P.a))=highBit l:=by
    by_cases hl:l≤0
    · have :=mul_nonpos_of_nonneg_of_nonpos hk.le hl
      rw[(highBit_neg _).mpr (by omega),(highBit_neg _).mpr hl]
    have :=mul_le_mul_of_nonneg_left (show 1≤l by omega) hk.le
    rw[(highBit_pos _).mpr (by omega),(highBit_pos _).mpr (by omega)]
  rwa[h]

end Oda.Concrete.Smooth

