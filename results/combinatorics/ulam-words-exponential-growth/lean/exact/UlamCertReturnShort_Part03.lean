import UlamTable

namespace OSP.UlamExact
private def t_loopB : Table := #[10245551713183322,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
426,
46,
106,
14,
26,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_0 : checkRows (S ++ B) t_loopB 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_4 : checkRows (S ++ B) t_loopB 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_8 : checkRows (S ++ B) t_loopB 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_12 : checkRows (S ++ B) t_loopB 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_16 : checkRows (S ++ B) t_loopB 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_20 : checkRows (S ++ B) t_loopB 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_24 : checkRows (S ++ B) t_loopB 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_28 : checkRows (S ++ B) t_loopB 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_32 : checkRows (S ++ B) t_loopB 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_36 : checkRows (S ++ B) t_loopB 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_40 : checkRows (S ++ B) t_loopB 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_44 : checkRows (S ++ B) t_loopB 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_48 : checkRows (S ++ B) t_loopB 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopB_52 : checkRows (S ++ B) t_loopB 52 54=true := by decide +kernel
private theorem rows_loopB : checkRows (S ++ B) t_loopB 0 ((S ++ B).length+1)=true :=
  (join_rows (by decide) (by decide) rows_loopB_0 (join_rows (by decide) (by decide) rows_loopB_4 (join_rows (by decide) (by decide) rows_loopB_8 (join_rows (by decide) (by decide) rows_loopB_12 (join_rows (by decide) (by decide) rows_loopB_16 (join_rows (by decide) (by decide) rows_loopB_20 (join_rows (by decide) (by decide) rows_loopB_24 (join_rows (by decide) (by decide) rows_loopB_28 (join_rows (by decide) (by decide) rows_loopB_32 (join_rows (by decide) (by decide) rows_loopB_36 (join_rows (by decide) (by decide) rows_loopB_40 (join_rows (by decide) (by decide) rows_loopB_44 (join_rows (by decide) (by decide) rows_loopB_48 rows_loopB_52)))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_loopB : checkSafe (S ++ B) t_loopB = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopB_0 : checkPrefRange (S ++ B) t_loopB 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopB_8 : checkPrefRange (S ++ B) t_loopB 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopB_16 : checkPrefRange (S ++ B) t_loopB 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopB_24 : checkPrefRange (S ++ B) t_loopB 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopB_32 : checkPrefRange (S ++ B) t_loopB 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopB_40 : checkPrefRange (S ++ B) t_loopB 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopB_48 : checkPrefRange (S ++ B) t_loopB 48 54=true := by decide +kernel
private theorem pref_loopB : checkPrefixes (S ++ B) t_loopB = true := (join_pref (by decide) (by decide) pre_loopB_0 (join_pref (by decide) (by decide) pre_loopB_8 (join_pref (by decide) (by decide) pre_loopB_16 (join_pref (by decide) (by decide) pre_loopB_24 (join_pref (by decide) (by decide) pre_loopB_32 (join_pref (by decide) (by decide) pre_loopB_40 pre_loopB_48))))))
def cert_loopB : Certified (S ++ B) := ⟨t_loopB,rows_loopB,safe_loopB,pref_loopB⟩
end OSP.UlamExact
