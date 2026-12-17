module

public import SharpCoverage

@[expose] public section


/-! Part 8 of 14 of the real contact cover.
The kernel checks every one of these 598 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part188 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 40 4 1) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.x (.leaf 40 4 1) (.leaf 40 4 1)))
      (.z
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 40 4 1)))
          (.y (.leaf 40 4 1) (.leaf 40 4 1)))
        (.x (.leaf 40 4 2) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part189 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1)) (.leaf 30 4 1))
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1))
          (.x (.leaf 30 4 1) (.leaf 40 3 1))))
      (.y (.leaf 30 4 1) (.leaf 40 4 1)))
    (.x
      (.y (.leaf 30 4 1) (.z (.x (.leaf 40 3 1) (.leaf 40 3 1)) (.leaf 40 4 1)))
      (.y (.leaf 40 3 2) (.leaf 40 4 2)))), ?_⟩
  decide +kernel

theorem part190 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
          (.x (.leaf 40 4 1) (.leaf 40 4 1)))
        (.z
          (.x
            (.y (.z (.leaf 0 0 0) (.leaf 40 4 1)) (.z (.leaf 0 0 0) (.leaf 40 4 1)))
            (.y (.leaf 40 4 1) (.leaf 40 4 1)))
          (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))))
      (.y
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 2))))
    (.x
      (.y
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1)))
      (.y (.leaf 40 4 2) (.leaf 40 4 2)))), ?_⟩
  decide +kernel

theorem part191 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 10 4 1) (.leaf 20 3 1)) (.x (.leaf 10 4 1) (.leaf 20 3 1)))
        (.z
          (.x (.y (.leaf 20 3 1) (.z (.leaf 20 4 1) (.leaf 30 3 1))) (.leaf 20 4 3))
          (.x (.y (.leaf 30 3 1) (.leaf 30 3 1)) (.leaf 30 3 2))))
      (.y (.leaf 20 3 2) (.leaf 30 4 2)))
    (.x (.y (.leaf 20 3 2) (.leaf 30 4 2)) (.leaf 30 4 2))), ?_⟩
  decide +kernel

theorem part192 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.leaf 30 4 1)
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 40 3 1)) (.leaf 40 3 1))
          (.x (.leaf 40 3 1) (.leaf 40 3 1))))
      (.y (.leaf 40 3 1) (.leaf 40 4 1)))
    (.x (.y (.leaf 30 4 1) (.leaf 40 4 1)) (.leaf 40 4 2))), ?_⟩
  decide +kernel

theorem part193 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
          (.x (.leaf 40 4 1) (.leaf 40 4 1)))
        (.z
          (.x
            (.y
              (.z (.leaf 0 0 0) (.leaf 40 4 1))
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1)))
            (.leaf 40 4 1))
          (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))))
      (.y (.leaf 40 4 3) (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 1))))
    (.x
      (.y
        (.z (.x (.leaf 40 4 1) (.leaf 40 3 2)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 2)))
      (.leaf 40 4 2))), ?_⟩
  decide +kernel

theorem part194 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z (.x (.leaf 40 4 2) (.leaf 40 3 2)) (.leaf 40 4 2))
    (.z (.x (.leaf 40 4 2) (.leaf 60 3 1)) (.leaf 40 4 3))), ?_⟩
  decide +kernel

theorem part195 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 40 4 2) (.leaf 40 3 2)) (.leaf 40 4 3))
      (.z (.x (.leaf 40 4 3) (.leaf 40 4 2)) (.x (.leaf 40 4 2) (.leaf 60 3 1))))
    (.y (.leaf 40 4 2) (.leaf 60 3 2))), ?_⟩
  decide +kernel

theorem part196 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 10 3 1)) (.leaf 10 4 1))
            (.leaf 10 4 1))
          (.x (.leaf 10 4 1) (.leaf 20 3 1)))
        (.z
          (.x
            (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 20 3 1)) (.leaf 20 4 1))
            (.y (.leaf 20 3 1) (.leaf 30 3 1)))
          (.x (.leaf 20 4 1) (.leaf 20 4 2))))
      (.y
        (.z (.leaf 10 4 2) (.leaf 20 3 2))
        (.z (.x (.leaf 20 4 2) (.leaf 30 3 2)) (.leaf 30 3 2))))
    (.x
      (.y
        (.z (.leaf 10 4 2) (.leaf 20 3 1))
        (.z (.x (.leaf 20 4 2) (.leaf 30 3 2)) (.leaf 30 3 2)))
      (.y (.leaf 30 3 1) (.leaf 40 3 2)))), ?_⟩
  decide +kernel

theorem part197 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 30 3 1)) (.leaf 30 4 1))
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1))
          (.x (.leaf 30 4 1) (.leaf 40 3 1))))
      (.y (.leaf 30 4 1) (.z (.x (.leaf 40 3 1) (.leaf 40 3 1)) (.leaf 40 4 1))))
    (.x
      (.y (.leaf 30 4 1) (.z (.x (.leaf 40 3 1) (.leaf 40 3 1)) (.leaf 40 3 2)))
      (.y (.leaf 40 3 2) (.leaf 40 3 3)))), ?_⟩
  decide +kernel

theorem part198 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))
          (.x (.leaf 40 4 1) (.leaf 40 4 1)))
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
          (.x (.leaf 40 4 1) (.leaf 40 4 1))))
      (.y
        (.z (.leaf 40 4 2) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))))
    (.x
      (.y (.leaf 40 4 2) (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1)))
      (.leaf 40 4 3))), ?_⟩
  decide +kernel

theorem part199 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 40 3 2) (.leaf 40 4 2)) (.leaf 40 3 3))
      (.x (.leaf 40 3 3) (.leaf 40 3 2)))
    (.z
      (.x (.y (.leaf 40 4 2) (.leaf 40 4 2)) (.leaf 40 4 2))
      (.x (.leaf 40 4 2) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part200 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.y (.leaf 40 3 2) (.leaf 40 3 2)) (.leaf 40 3 2)) (.leaf 40 4 2))
      (.z (.x (.leaf 40 4 2) (.leaf 40 4 2)) (.x (.leaf 40 4 2) (.leaf 60 3 1))))
    (.y (.leaf 40 4 2) (.leaf 40 4 2))), ?_⟩
  decide +kernel

theorem part201 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo startD))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 30 3 1) (.leaf 40 3 2)) (.leaf 40 3 2))
      (.x (.leaf 40 3 2) (.leaf 40 3 1)))
    (.z
      (.x (.y (.leaf 40 4 2) (.leaf 40 4 2)) (.leaf 60 3 2))
      (.x (.leaf 40 4 2) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part202 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part203 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part204 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.z
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part205 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part206 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part207 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1)))))), ?_⟩
  decide +kernel

theorem part208 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part209 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))))), ?_⟩
  decide +kernel

theorem part210 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 40 4 1) (.leaf 40 4 2)))
    (.x (.y (.leaf 40 4 1) (.z (.leaf 40 4 1) (.leaf 40 4 1))) (.leaf 40 4 1))), ?_⟩
  decide +kernel

theorem part211 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1))))
      (.y
        (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 1))))
    (.x
      (.y
        (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 1)))
      (.y (.leaf 60 3 1) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part212 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part213 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part214 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 60 4 2) (.z (.leaf 60 4 1) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part215 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part216 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.leaf 60 4 1) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part217 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1)))
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))
    (.z
      (.x
        (.y
          (.z (.leaf 60 4 1) (.leaf 60 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.leaf 60 4 2))
      (.x (.leaf 60 4 2) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part218 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
