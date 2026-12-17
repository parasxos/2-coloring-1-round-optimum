module

public import SharpCoverage

@[expose] public section


/-! Part 6 of 14 of the real contact cover.
The kernel checks every one of these 591 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part127 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part128 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part129 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part130 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 60 4 2) (.leaf 60 4 1)) (.x (.leaf 60 4 1) (.leaf 0 0 0)))
          (.z
            (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.x (.leaf 80 4 1) (.leaf 0 0 0))))
        (.y (.leaf 80 3 1) (.leaf 0 0 0)))
      (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.leaf 0 0 0))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part131 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo startD))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part132 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part133 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part134 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
      (.z
        (.x
          (.leaf 0 0 0)
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part135 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo startD))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z
            (.x (.leaf 0 0 0) (.leaf 0 0 0))
            (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part136 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part137 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 10 3 1)) (.leaf 10 4 1))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 20 4 1)))
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 20 3 1)) (.leaf 20 4 1))))), ?_⟩
  decide +kernel

theorem part138 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.y (.leaf 10 3 1) (.leaf 10 4 1))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 20 3 1) (.leaf 20 4 1)))))
    (.y
      (.z (.x (.y (.leaf 10 3 1) (.leaf 10 4 1)) (.leaf 10 4 1)) (.leaf 10 4 2))
      (.z
        (.x (.y (.leaf 20 3 1) (.leaf 20 4 1)) (.leaf 20 4 1))
        (.x (.leaf 20 4 1) (.leaf 20 4 2))))), ?_⟩
  decide +kernel

theorem part139 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part140 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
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
        (.z (.x (.leaf 0 0 0) (.leaf 30 3 1)) (.leaf 30 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 30 4 1)) (.x (.leaf 30 4 1) (.leaf 40 3 1)))))), ?_⟩
  decide +kernel

theorem part141 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1))))
      (.y
        (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.x (.leaf 40 4 1) (.leaf 40 4 1)))))), ?_⟩
  decide +kernel

theorem part142 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.leaf 30 4 1) (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 3 1)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 40 4 1)) (.z (.leaf 0 0 0) (.leaf 40 4 1)))
        (.y (.leaf 40 4 1) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part143 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 30 4 1)) (.x (.leaf 0 0 0) (.leaf 40 3 1))))
        (.y (.leaf 30 4 1) (.leaf 40 4 1)))
      (.x (.y (.leaf 30 4 1) (.leaf 40 4 1)) (.y (.leaf 40 3 1) (.leaf 40 3 2))))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1)))
        (.y (.leaf 40 4 1) (.leaf 40 4 1)))
      (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 2)))), ?_⟩
  decide +kernel

theorem part144 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo startD))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part145 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.z (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part146 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part147 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part148 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x
            (.y (.leaf 0 0 0) (.leaf 0 0 0))
            (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part149 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part150 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part151 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part152 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part153 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part154 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo startD))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z
            (.leaf 0 0 0)
            (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
          (.z
            (.leaf 0 0 0)
            (.x
              (.leaf 0 0 0)
              (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z
            (.leaf 0 0 0)
            (.x
              (.leaf 0 0 0)
              (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part155 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part156 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part157 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 40 4 1) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 40 4 1)) (.z (.leaf 0 0 0) (.leaf 40 4 1))))))), ?_⟩
  decide +kernel

theorem part158 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 40 4 1)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.x (.leaf 40 4 1) (.leaf 40 4 1)))
      (.z
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y (.leaf 40 4 1) (.leaf 40 4 1)))
        (.x (.leaf 40 4 1) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part159 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
