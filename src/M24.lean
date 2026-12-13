import M23

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem no_common (H₁:S.Reaches z i (B a) n (X a)) (H₂:S.Reaches z i (B b) n (X b))
    (hab:a≠b) (hc:B b=B a) (hn:S.ActiveRow i n): False:=by
  classical
  obtain ⟨u,hu,hb,hq⟩:=A.blade R hab hc
  have head:=A.escape R H₁ H₂ hu hq
  have pos:∃d:R4,S.normal i d=0 ∧ 0<extend n d:=by
    obtain ⟨x,hx,h'⟩:=hn
    have he:S.normal i (embed x)=0:=by rw [normal,extend_at,hx,Int.cast_zero]
    rcases h'.lt_or_gt with e|e
    · exact ⟨-embed x,by rw [map_neg,he,neg_zero],
        by rw [map_neg,extend_at,neg_pos];exact_mod_cast e⟩
    exact ⟨embed x,he,by rw [extend_at];exact_mod_cast e⟩
  obtain ⟨d,hi,hd⟩:=pos
  have aux(l):∃m:ℤ,B l=B a→S.Legal z i (B l) (m • N l+N b) ((m • N l+N b) (X l)):=by
    by_cases hh:B l=B a
    · have h:S.Legal z i (B l) (N b) (T b):=by rw [hh,←hc];exact A.valid b
      obtain ⟨m,hm⟩:=(A.clean l).bend R h
      exact ⟨m,fun _=>hm⟩
    exact ⟨0,fun e=>(hh e).elim⟩
  choose m hm using aux
  let f:=fun l=>m l • N l+N b
  obtain ⟨q,_,hq'⟩:=Finset.exists_max_image Finset.univ (fun l=> -extend (f l) d)
    ⟨a,Finset.mem_univ _⟩
  let t:= -extend (f q) d
  obtain ⟨l,hl,h₁,h₂,ht⟩:=A.elsewhere R H₁ H₂ (d:=d+t • u)
    (by rw [map_add,map_smul,hi,hu,smul_zero,add_zero])
    (by rw [map_add,map_smul,head,smul_zero,add_zero];exact hd)
  have hh:extend (f l) u=1:=by
    unfold f
    rw [map_add,map_zsmul,LinearMap.add_apply,LinearMap.smul_apply,hb,hq l hl h₁ h₂,smul_zero,zero_add]
  have hy:extend (f l) (d+t • u)<0:=ht _ (hm l hl)
  rw [map_add,map_smul,hh,smul_eq_mul,mul_one] at hy
  have hz:-extend (f l) d≤t:=hq' l (Finset.mem_univ _)
  linarith only [hy,hz]

end Team

end Oda.Concrete.Smooth

