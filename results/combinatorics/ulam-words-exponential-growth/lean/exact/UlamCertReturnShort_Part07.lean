import UlamTable

namespace OSP.UlamExact
private def t_ret3 : Table := #[10245551713183322,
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
private theorem rows_ret3_0 : checkRows (rep 3 ++ qshort 3) t_ret3 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_4 : checkRows (rep 3 ++ qshort 3) t_ret3 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_8 : checkRows (rep 3 ++ qshort 3) t_ret3 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_12 : checkRows (rep 3 ++ qshort 3) t_ret3 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_16 : checkRows (rep 3 ++ qshort 3) t_ret3 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_20 : checkRows (rep 3 ++ qshort 3) t_ret3 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_24 : checkRows (rep 3 ++ qshort 3) t_ret3 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_28 : checkRows (rep 3 ++ qshort 3) t_ret3 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_32 : checkRows (rep 3 ++ qshort 3) t_ret3 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_36 : checkRows (rep 3 ++ qshort 3) t_ret3 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_40 : checkRows (rep 3 ++ qshort 3) t_ret3 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_44 : checkRows (rep 3 ++ qshort 3) t_ret3 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_48 : checkRows (rep 3 ++ qshort 3) t_ret3 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret3_52 : checkRows (rep 3 ++ qshort 3) t_ret3 52 54=true := by decide +kernel
private theorem rows_ret3 : checkRows (rep 3 ++ qshort 3) t_ret3 0 ((rep 3 ++ qshort 3).length+1)=true :=
  (join_rows (by decide) (by decide) rows_ret3_0 (join_rows (by decide) (by decide) rows_ret3_4 (join_rows (by decide) (by decide) rows_ret3_8 (join_rows (by decide) (by decide) rows_ret3_12 (join_rows (by decide) (by decide) rows_ret3_16 (join_rows (by decide) (by decide) rows_ret3_20 (join_rows (by decide) (by decide) rows_ret3_24 (join_rows (by decide) (by decide) rows_ret3_28 (join_rows (by decide) (by decide) rows_ret3_32 (join_rows (by decide) (by decide) rows_ret3_36 (join_rows (by decide) (by decide) rows_ret3_40 (join_rows (by decide) (by decide) rows_ret3_44 (join_rows (by decide) (by decide) rows_ret3_48 rows_ret3_52)))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_ret3 : checkSafe (rep 3 ++ qshort 3) t_ret3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret3_0 : checkPrefRange (rep 3 ++ qshort 3) t_ret3 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret3_8 : checkPrefRange (rep 3 ++ qshort 3) t_ret3 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret3_16 : checkPrefRange (rep 3 ++ qshort 3) t_ret3 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret3_24 : checkPrefRange (rep 3 ++ qshort 3) t_ret3 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret3_32 : checkPrefRange (rep 3 ++ qshort 3) t_ret3 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret3_40 : checkPrefRange (rep 3 ++ qshort 3) t_ret3 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret3_48 : checkPrefRange (rep 3 ++ qshort 3) t_ret3 48 54=true := by decide +kernel
private theorem pref_ret3 : checkPrefixes (rep 3 ++ qshort 3) t_ret3 = true := (join_pref (by decide) (by decide) pre_ret3_0 (join_pref (by decide) (by decide) pre_ret3_8 (join_pref (by decide) (by decide) pre_ret3_16 (join_pref (by decide) (by decide) pre_ret3_24 (join_pref (by decide) (by decide) pre_ret3_32 (join_pref (by decide) (by decide) pre_ret3_40 pre_ret3_48))))))
def cert_ret3 : Certified (rep 3 ++ qshort 3) := ⟨t_ret3,rows_ret3,safe_ret3,pref_ret3⟩
end OSP.UlamExact
