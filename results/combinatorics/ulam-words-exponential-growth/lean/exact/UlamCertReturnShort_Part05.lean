import UlamTable

namespace OSP.UlamExact
private def t_ret1 : Table := #[10245551713183322,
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
private theorem rows_ret1_0 : checkRows (rep 1 ++ qshort 1) t_ret1 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_4 : checkRows (rep 1 ++ qshort 1) t_ret1 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_8 : checkRows (rep 1 ++ qshort 1) t_ret1 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_12 : checkRows (rep 1 ++ qshort 1) t_ret1 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_16 : checkRows (rep 1 ++ qshort 1) t_ret1 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_20 : checkRows (rep 1 ++ qshort 1) t_ret1 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_24 : checkRows (rep 1 ++ qshort 1) t_ret1 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_28 : checkRows (rep 1 ++ qshort 1) t_ret1 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_32 : checkRows (rep 1 ++ qshort 1) t_ret1 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_36 : checkRows (rep 1 ++ qshort 1) t_ret1 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_40 : checkRows (rep 1 ++ qshort 1) t_ret1 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_44 : checkRows (rep 1 ++ qshort 1) t_ret1 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_48 : checkRows (rep 1 ++ qshort 1) t_ret1 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret1_52 : checkRows (rep 1 ++ qshort 1) t_ret1 52 54=true := by decide +kernel
private theorem rows_ret1 : checkRows (rep 1 ++ qshort 1) t_ret1 0 ((rep 1 ++ qshort 1).length+1)=true :=
  (join_rows (by decide) (by decide) rows_ret1_0 (join_rows (by decide) (by decide) rows_ret1_4 (join_rows (by decide) (by decide) rows_ret1_8 (join_rows (by decide) (by decide) rows_ret1_12 (join_rows (by decide) (by decide) rows_ret1_16 (join_rows (by decide) (by decide) rows_ret1_20 (join_rows (by decide) (by decide) rows_ret1_24 (join_rows (by decide) (by decide) rows_ret1_28 (join_rows (by decide) (by decide) rows_ret1_32 (join_rows (by decide) (by decide) rows_ret1_36 (join_rows (by decide) (by decide) rows_ret1_40 (join_rows (by decide) (by decide) rows_ret1_44 (join_rows (by decide) (by decide) rows_ret1_48 rows_ret1_52)))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_ret1 : checkSafe (rep 1 ++ qshort 1) t_ret1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret1_0 : checkPrefRange (rep 1 ++ qshort 1) t_ret1 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret1_8 : checkPrefRange (rep 1 ++ qshort 1) t_ret1 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret1_16 : checkPrefRange (rep 1 ++ qshort 1) t_ret1 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret1_24 : checkPrefRange (rep 1 ++ qshort 1) t_ret1 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret1_32 : checkPrefRange (rep 1 ++ qshort 1) t_ret1 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret1_40 : checkPrefRange (rep 1 ++ qshort 1) t_ret1 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret1_48 : checkPrefRange (rep 1 ++ qshort 1) t_ret1 48 54=true := by decide +kernel
private theorem pref_ret1 : checkPrefixes (rep 1 ++ qshort 1) t_ret1 = true := (join_pref (by decide) (by decide) pre_ret1_0 (join_pref (by decide) (by decide) pre_ret1_8 (join_pref (by decide) (by decide) pre_ret1_16 (join_pref (by decide) (by decide) pre_ret1_24 (join_pref (by decide) (by decide) pre_ret1_32 (join_pref (by decide) (by decide) pre_ret1_40 pre_ret1_48))))))
def cert_ret1 : Certified (rep 1 ++ qshort 1) := ⟨t_ret1,rows_ret1,safe_ret1,pref_ret1⟩
end OSP.UlamExact
