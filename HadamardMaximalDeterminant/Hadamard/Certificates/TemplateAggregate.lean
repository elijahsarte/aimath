module

public import Hadamard.Bounds.TemplateRelabel
public import Hadamard.Certificates.Template5558
public import Hadamard.Certificates.TemplateMatrices.Template01
public import Hadamard.Certificates.TemplateMatrices.Template02
public import Hadamard.Certificates.TemplateMatrices.Template03
public import Hadamard.Certificates.TemplateMatrices.Template04
public import Hadamard.Certificates.TemplateMatrices.Template05
public import Hadamard.Certificates.TemplateMatrices.Template06
public import Hadamard.Certificates.TemplateMatrices.Template07
public import Hadamard.Certificates.TemplateMatrices.Template08
public import Hadamard.Certificates.TemplateMatrices.Template09
public import Hadamard.Certificates.TemplateMatrices.Template10
public import Hadamard.Certificates.TemplateMatrices.Template11
public import Hadamard.Certificates.TemplateMatrices.Template12
public import Hadamard.Certificates.TemplateMatrices.Template13
public import Hadamard.Certificates.TemplateMatrices.Template14
public import Hadamard.Certificates.TemplateMatrices.Template15
@[expose] public section

namespace Hadamard

def excludedTemplates23 : Fin 16 → ZMatrix 23 := ![gram5558, gramR11_01, gramR11_02, gramR11_03, gramR11_04, gramR11_05, gramR11_06, gramR11_07, gramR11_08, gramR11_09, gramR11_10, gramR11_11, gramR11_12, gramR11_13, gramR11_14, gramR11_15]

theorem excludedTemplates23_no_gram (k : Fin 16) (A : ZMatrix 23)
    (hA : IsSign A) (hd : A.det ≠ 0) (e : Fin 23 ≃ Fin 23)
    (he : (gram A).submatrix e e = excludedTemplates23 k) : False := by
  apply template_exclusion_reindex (excludedTemplates23 k) _ A hA hd e he
  fin_cases k
  · intro B hB hdB hG
    exact no_gram5558 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_01 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_02 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_03 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_04 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_05 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_06 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_07 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_08 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_09 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_10 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_11 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_12 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_13 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_14 hB hdB hG
  · intro B hB hdB hG
    exact no_gramR11_15 hB hdB hG

end Hadamard
