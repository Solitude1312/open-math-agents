using System;
using System.Collections.Generic;

public static class Return261
{
    // Direct integral residual of the expansion of 1. Alternate choices at
    // a two-interior-child split have identical future split times.
    public static long[] Times(long end)
    {
        if (end < 1 || end > long.MaxValue / 4)
            throw new ArgumentOutOfRangeException(nameof(end));
        long residual = 1;
        var visits = new List<long>();
        for (long n = 1; n <= end; n++)
        {
            long doubled = residual * 2;
            if (doubled == n + 1)
                visits.Add(n);
            residual = doubled <= n ? doubled : doubled - n;
        }
        return visits.ToArray();
    }
}
