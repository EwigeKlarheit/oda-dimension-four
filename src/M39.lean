import M38

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Scale
variable {u:L4} {h d:ℤ} (F:Scale X P 3 u h d)
include F

theorem partner : ∃j:Fin 4,j≠3 ∧ vol X P∣(num X P u j+num X P u 3):=by
  obtain ⟨A,a,ha⟩:=F.wheel 0
  obtain ⟨B,b,hb⟩:=F.wheel 1
  obtain ⟨C,c,hc⟩:=F.wheel 2
  have p:=F.big
  have law(m:ℤ)(hm:m%d≠0):A m+B m+C m=d+m%d:=by
    have hn: -m%d≠0:=mt Int.dvd_of_emod_eq_zero (by
      rw [dvd_neg];exact mt Int.emod_eq_zero_of_dvd hm)
    have he:=(F.all _ hn).1
    rw[Fin.sum_univ_four,←ha,←hb,←hc,F.dir,Int.neg_emod,if_neg (mt Int.emod_eq_zero_of_dvd hm),
      Int.natCast_natAbs,abs_of_pos (show 0<d by omega)] at he
    exact mul_left_cancel₀ F.hp.ne' (by linarith only [he])
  have aux (j:Fin 4) (e:h=res X P ((-(1:ℤ)) • u) j):
      vol X P ∣ num X P u j+num X P u 3:=by
    rw[res,map_smul,Pi.smul_apply,smul_eq_mul,neg_one_mul] at e
    have he:-num X P u j≡num X P u 3 [ZMOD vol X P]:=by
      change -num X P u j%vol X P=num X P u 3%vol X P
      have : h<vol X P:=by rw[F.hd];nlinarith only [F.hp,p]
      rw [←e,F.hu,Int.emod_eq_of_lt F.hp.le this]
    simpa[add_comm] using Int.modEq_iff_dvd.mp he
  rcases scarf a b c law with e|e|e
  · exact ⟨0,by decide,aux 0 (by rw[←ha,e,mul_one])⟩
  · exact ⟨1,by decide,aux 1 (by rw[←hb,e,mul_one])⟩
  exact ⟨2,by decide,aux 2 (by rw[←hc,e,mul_one])⟩

end Scale

end Oda.Concrete.White

