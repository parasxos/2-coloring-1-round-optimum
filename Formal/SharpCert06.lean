module

public import SharpCoverage

@[expose] public section


/-! Part 7 of 14 of the real contact cover.
The kernel checks every one of these 581 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part160 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.leaf 60 4 1)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 60 4 1) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part161 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 60 4 1) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))
    (.y
      (.z
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
          (.y (.leaf 60 3 1) (.leaf 60 3 1)))
        (.x (.y (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 1)))
      (.z (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1)) (.leaf 60 4 2)))), ?_⟩
  decide +kernel

theorem part162 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.leaf 40 4 2) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part163 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.leaf 40 4 1)))
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.leaf 60 4 1)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
      (.y (.z (.x (.leaf 0 0 0) (.leaf 60 3 1)) (.leaf 60 3 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part164 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.x (.leaf 40 4 1) (.leaf 40 4 1)))
          (.z
            (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))
            (.x (.leaf 40 4 1) (.leaf 60 3 1))))
        (.y
          (.z (.leaf 40 4 1) (.leaf 40 4 1))
          (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 1))))
      (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 2)))
    (.z
      (.x
        (.y
          (.z
            (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 3 1))
            (.x (.leaf 60 3 1) (.leaf 60 3 1)))
          (.z (.x (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1)))
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part165 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part166 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 60 4 1) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part167 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.leaf 60 4 1))))
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 60 4 1)) (.x (.leaf 60 4 1) (.leaf 60 4 1)))
      (.z (.x (.leaf 60 4 2) (.leaf 60 4 1)) (.x (.leaf 60 4 1) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part168 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part169 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part170 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y (.leaf 60 4 1) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part171 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part172 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 80 4 1)))
        (.y (.leaf 60 4 1) (.leaf 0 0 0)))
      (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part173 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part174 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 10 4 1))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 10 4 1)))
      (.y (.leaf 10 3 1) (.leaf 10 4 1)))), ?_⟩
  decide +kernel

theorem part175 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 20 4 1)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 20 3 1) (.z (.x (.leaf 0 0 0) (.leaf 30 3 1)) (.leaf 20 4 1))))), ?_⟩
  decide +kernel

theorem part176 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 10 4 1))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 10 3 1)) (.leaf 10 4 1)))), ?_⟩
  decide +kernel

theorem part177 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 20 3 1)) (.leaf 20 3 1))
        (.z (.leaf 20 4 1) (.leaf 20 4 1))))), ?_⟩
  decide +kernel

theorem part178 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 10 3 1) (.leaf 10 4 1)) (.leaf 10 4 1))
      (.x (.leaf 10 4 1) (.leaf 20 3 1)))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 20 3 1)) (.leaf 20 3 1))
          (.z (.leaf 20 4 2) (.leaf 20 4 1)))
        (.y (.leaf 20 3 1) (.leaf 30 3 1)))
      (.x (.y (.leaf 20 3 1) (.leaf 30 3 1)) (.leaf 30 3 2)))), ?_⟩
  decide +kernel

theorem part179 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part180 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part181 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 30 4 1)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 40 3 1)))))), ?_⟩
  decide +kernel

theorem part182 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 30 4 1)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 30 4 1)))))
    (.y
      (.z (.x (.leaf 30 4 1) (.leaf 30 4 1)) (.leaf 30 4 1))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 3 1))
        (.x (.leaf 30 4 1) (.leaf 40 3 1))))), ?_⟩
  decide +kernel

theorem part183 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 40 4 1) (.leaf 40 4 1))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y
            (.z (.leaf 0 0 0) (.leaf 40 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))))))), ?_⟩
  decide +kernel

theorem part184 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 40 4 1) (.leaf 40 4 1))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 40 4 1)) (.z (.leaf 0 0 0) (.leaf 40 4 1))))))
    (.y
      (.z
        (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.x (.leaf 40 4 1) (.leaf 40 4 1)))
      (.z
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 40 4 1)) (.z (.leaf 0 0 0) (.leaf 40 4 1)))
          (.y (.leaf 40 4 1) (.leaf 40 4 1)))
        (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part185 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.leaf 0 0 0))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part186 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1)) (.leaf 30 4 1))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1))
        (.x (.leaf 30 4 1) (.leaf 40 3 1))))), ?_⟩
  decide +kernel

theorem part187 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 40 4 1) (.leaf 40 4 1))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 40 4 1)) (.z (.leaf 0 0 0) (.leaf 40 4 1))))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
